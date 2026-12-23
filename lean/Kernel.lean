import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`Orbit).isPrefixOf n || n == `Conventions

/- Check the transitive declaration graph, including both types and
bodies, after replay. A rational or twelve-point input in the first
two proofs, even far down the chain, invalidates the run. -/
private def dependencies (decls : Std.HashMap Name ConstantInfo)
    (n : Name) : IO NameSet := do
  let mut todo := [n]
  let mut reached : NameSet := {}
  while !todo.isEmpty do
    let k := todo.head!
    todo := todo.tail
    if reached.contains k then continue
    let some c := decls[k]? | throw <| IO.userError s!"unknown declaration {k}"
    reached := reached.insert k
    for dep in c.getUsedConstantsAsSet.toList do
      if decls.contains dep && !(reached.contains dep) then
        todo := dep :: todo
  return reached

private def scope (decls : Std.HashMap Name ConstantInfo) (env : Environment)
    (n : Name) (p o : Bool) : IO Unit := do
  let some (.thmInfo info) := decls[n]? | throw <| IO.userError s!"not a theorem {n}"
  let seen ← dependencies decls n
  let ty := info.type.getUsedConstantsAsSet
  for (port, adapter, status) in
      [(`Runner.Rational.PInput, `Runner.Rational.PInput.specialize, p),
       (`Runner.Twelve.OInput, `Runner.Twelve.OInput.specialize, o)] do
    unless ty.contains port == status && seen.contains port == status &&
        seen.contains adapter == status do
      throw <| IO.userError s!"unexpected comparison dependency of {n} at {port}"
  for dep in seen.toList do
    if (!p && (`Runner.Rational).isPrefixOf dep) || (!o && (`Runner.Twelve).isPrefixOf dep) then
      throw <| IO.userError s!"out of scope dependency of {n} at {dep}"
  let task : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
  let (_, s) := (task.run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundations for {n}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "Orbit").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("Orbit." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    if modules.contains mod then throw <| IO.userError s!"repeated module {mod}"
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo a =>
        unless a.safety == .safe do throw <| IO.userError s!"unexpected safety flag {c.name}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  unless modules.toList.length == 382 do throw <| IO.userError "module count mismatch"
  for key in [`Runner.wt_nonneg, `Runner.wt_pos, `Runner.wt_zero,
      `Runner.wt_one, `Runner.wt_mul, `Runner.wt_mono,
      `Runner.wt_four, `Runner.wt_four', `Runner.wt_root,
      `Runner.root4, `Runner.wt_bound, `Runner.wt_scale,
      `Runner.wt_tangent, `Runner.wt_small, `Runner.wt_schwarz,
      `Runner.bp_pos, `Runner.bp_nn, `Runner.bp_strict,
      `Runner.bp_mono, `Runner.bp_le, `Runner.bp_lt,
      `Runner.bp_zero, `Runner.bp_one, `Runner.one_le_bp,
      `Runner.one_lt_bp, `Runner.bp_add, `Runner.bp_sub,
      `Runner.bp_neg, `Runner.bp_rpow, `Runner.bp_pow,
      `Runner.bp_nat, `Runner.bp_cast, `Runner.log_bp,
      `Runner.logTwo_pos, `Runner.bp_bits, `Runner.bits_bp,
      `Runner.bits_mono, `Runner.bp_le_iff, `Runner.le_bp_iff,
      `Runner.bits_cast, `Runner.log_bits, `Runner.red_pos,
      `Runner.red_dvd, `Runner.red_mul, `Runner.red_mul',
      `Runner.red_cross, `Runner.red_cop, `Runner.red_inj,
      `Runner.ord_red, `Runner.ord_mul, `Runner.ord_prime_mem,
      `Runner.ord_of_not_mem, `Runner.pack_pos, `Runner.ord_pack,
      `Runner.cover_exists, `Runner.Covers.sub, `Runner.PosSet.sub,
      `Runner.Primes.sub, `Runner.card_cases, `Runner.card_groups,
      `Runner.card_equal_groups, `Runner.card_image_bound, `Runner.Twelve.two_nn,
      `Runner.Twelve.three_nn, `Runner.Twelve.Place.AtLeast.of_ne, `Runner.Twelve.Place.AtLeast.relax,
      `Runner.Twelve.Place.AtLeast.add, `Runner.Twelve.Place.one, `Runner.Twelve.Place.pow,
      `Runner.Twelve.Place.neg, `Runner.Twelve.Place.AtLeast.neg, `Runner.Twelve.Place.AtLeast.sub] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Twelve.Place.AtLeast.mul, `Runner.Twelve.Place.AtLeast.cancel, `Runner.Trio.charge,
      `Runner.Trio.trees_zero, `Runner.Trio.trees_succ, `Runner.Trio.trees_nn,
      `Runner.Trio.split_pair, `Runner.Trio.quotient_pos, `Runner.Trio.trees_submul,
      `Runner.power_step, `Runner.power_sum, `Runner.fifth_sum,
      `Runner.power_sum_short, `Runner.Rational.Prism.Fits.zero, `Runner.Rational.Prism.Fits.add,
      `Runner.Rational.Prism.Fits.times, `Runner.Rational.Prism.Fits.pure, `Runner.Rational.Prism.Fits.trivial,
      `Runner.Rational.Prism.saturation, `Runner.prob_nn, `Runner.prob_sum,
      `Runner.simplex_compact, `Runner.prob_uniform, `Runner.prob_nonempty,
      `Runner.prob_scaled, `Runner.score_swap, `Runner.reach_max,
      `Runner.reach_prod, `Runner.score_max, `Runner.prob_control,
      `Runner.prob_dual, `Runner.row_formula, `Runner.marginal,
      `Runner.rad4_nn, `Runner.rad4_four, `Runner.rad4_mono,
      `Runner.tangent_rad4, `Runner.tail_mono, `Runner.tail_half,
      `Runner.gate_change, `Runner.gate_mono, `Runner.Rational.Prism.Bracket.binomial,
      `Runner.Rational.Prism.Bracket.contact, `Runner.Rational.Prism.Bracket.zeroWeight, `Runner.Rational.Prism.co_cancel,
      `Runner.Rational.Prism.ev_cancel, `Runner.Rational.Prism.Bracket.reading, `Runner.score_control,
      `Runner.prob_sub, `Runner.score_extend, `Runner.Balanced.row,
      `Runner.Balanced.col, `Runner.Balanced.mass_nn, `Runner.Balanced.sub,
      `Runner.Twelve.Local.LogOK.raise, `Runner.Twelve.Local.Smooth.raise, `Runner.Twelve.Local.LogOK.smooth,
      `Runner.Twelve.Local.Smooth.logOK, `Runner.Twelve.Local.LogOK.prod, `Runner.Twelve.Local.LogOK.factor,
      `Runner.Twelve.Local.exact_one, `Runner.Twelve.Local.congr_mul, `Runner.Twelve.Local.LogOK.root,
      `Runner.indexOf_mono, `Runner.indexOf_lt, `Runner.indexOf_inj,
      `Runner.indexOf_range, `Runner.indexOf_le, `Runner.logTwoLo,
      `Runner.logTwoHi, `Runner.bp_small, `Runner.bp_lower_const] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.bp_sqrt, `Runner.bp_multiply, `Runner.bp_scale,
      `Runner.Line.enlarge, `Runner.Line.Outer.mono, `Runner.Line.walk,
      `Runner.Line.cover, `Runner.Graphs.Graph.places_pos, `Runner.Graphs.Graph.poor_comm,
      `Runner.Graphs.Graph.neighbors_sub, `Runner.Graphs.Graph.defective_expand, `Runner.bit_on,
      `Runner.bit_off, `Runner.bit_cases, `Runner.bit_nn,
      `Runner.bit_le, `Runner.bit_and, `Runner.bit_neg,
      `Runner.bit_mul, `Runner.residue_exists, `Runner.sum_residue_once,
      `Runner.sum_residue, `Runner.sum_meets, `Runner.lift_residue,
      `Runner.shun_count, `Runner.gate_anti, `Runner.root_bridge,
      `Runner.tail_scalar, `Runner.Trio.reciprocal_sum, `Runner.Trio.sum_by_product,
      `Runner.Trio.reciprocal_trees, `Runner.Trio.log_width, `Runner.Trio.div_floor_cast,
      `Runner.Trio.total_trees, `Runner.area_nn, `Runner.area_empty,
      `Runner.area_all, `Runner.area_le_one, `Runner.area_mono,
      `Runner.area_union, `Runner.area_biUnion, `Runner.area_cover,
      `Runner.oo_integral, `Runner.turn_eq, `Runner.turn_period,
      `Runner.chi_pos, `Runner.chi_out, `Runner.chi_cases,
      `Runner.chi_meas, `Runner.area_turn, `Runner.area_interval,
      `Runner.arc_meas, `Runner.arc_per, `Runner.arc_slice,
      `Runner.arc_len, `Runner.arc_upper, `Runner.arc_of_point,
      `Runner.arc_ball, `Runner.arc_split, `Runner.Twelve.Local.Smooth.sum,
      `Runner.Twelve.Local.minus, `Runner.Twelve.Local.LogOK.neg, `Runner.Twelve.Local.Smooth.neg,
      `Runner.Twelve.Local.Smooth.diff, `Runner.Twelve.Local.Smooth.prod, `Runner.Twelve.Local.value_div,
      `Runner.Twelve.Local.Smooth.chart, `Runner.Trio.blank_nn, `Runner.Trio.two_nn,
      `Runner.Trio.three_nn, `Runner.Trio.consec, `Runner.Trio.at_two] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Trio.at_three, `Runner.Trio.other, `Runner.Trio.test_symm,
      `Runner.Trio.drops, `Runner.Trio.lower_arg, `Runner.Trio.at_zero,
      `Runner.Trio.minorant, `Runner.Trio.gain, `Runner.Trio.declining,
      `Runner.Trio.declining_from, `Runner.Trio.growing, `Runner.Trio.below_double,
      `Runner.Trio.massAt_nn, `Runner.Trio.meetings_massAt, `Runner.Trio.meetings_fibers,
      `Runner.Trio.meetings_cost, `Runner.Trio.start_model, `Runner.Trio.TreeModel.pair,
      `Runner.vgap_comm, `Runner.vgap_self, `Runner.geo_on,
      `Runner.side_geom, `Runner.crossing_nn, `Runner.cross_bound,
      `Runner.Graphs.Graph.defects_total, `Runner.Graphs.Graph.defects_nn, `Runner.Graphs.Graph.second_moment,
      `Runner.Graphs.Graph.good_neighborhood, `Runner.Rational.Realizes.bound, `Runner.Rational.Continued.bound,
      `Runner.Rational.Continued.zero, `Runner.wrap_nn, `Runner.wrap_le,
      `Runner.wrap_shift, `Runner.wrap_diff, `Runner.wrap_cont,
      `Runner.wrap_at, `Runner.distV_cont, `Runner.distV_per,
      `Runner.good_meas, `Runner.surv_nn, `Runner.surv_le,
      `Runner.surv_anti, `Runner.surv_witness, `Runner.Trio.level_pos,
      `Runner.Trio.collision_pos, `Runner.Trio.dust_pos, `Runner.Trio.asymmetry,
      `Runner.Trio.slope, `Runner.Trio.value_anti, `Runner.Trio.plain_slack,
      `Runner.cs_grid, `Runner.left_geom, `Runner.mean_geom,
      `Runner.kernel_bound, `Runner.Graphs.Graph.cut_bad, `Runner.Graphs.Graph.core_exists,
      `Runner.Trio.pairings_diagonal, `Runner.Trio.pairings_le, `Runner.Trio.pairing_sum,
      `Runner.Trio.pivot_charge, `Runner.Trio.pivot_bound, `Runner.Twelve.Cover.i_nz,
      `Runner.Twelve.Cover.z_nz, `Runner.Twelve.Cover.vi, `Runner.Twelve.Cover.vz,
      `Runner.Twelve.Cover.rho, `Runner.Twelve.Cover.rho_nz, `Runner.Twelve.Cover.vrho,
      `Runner.Twelve.Cover.i_reg, `Runner.Twelve.Cover.z_reg, `Runner.Twelve.Cover.vfour] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Trio.in_palette, `Runner.Trio.sum_palette, `Runner.Trio.prize_bounds,
      `Runner.Trio.bonus_eq, `Runner.Trio.ordinary, `Runner.Trio.factorial,
      `Runner.Trio.penalty_le, `Runner.Trio.bonus_le, `Runner.box_swap,
      `Runner.box_nonneg, `Runner.cell_sum, `Runner.box_lift,
      `Runner.grid_marginal, `Runner.Balanced.grid, `Runner.Grid.swap,
      `Runner.wrap_min, `Runner.good_exact, `Runner.survival_period,
      `Runner.clearance_cont, `Runner.clearance_turn, `Runner.ML_attained,
      `Runner.ML_of_survival, `Runner.Trio.counts_nn, `Runner.Trio.square_sum,
      `Runner.Trio.counts_double, `Runner.Trio.counts_terminal, `Runner.Trio.tree_square,
      `Runner.Trio.iterate_counts, `Runner.own_per, `Runner.own_unique,
      `Runner.own_meas, `Runner.share_meas, `Runner.share_per,
      `Runner.share_nn, `Runner.share_some, `Runner.share_le,
      `Runner.Graphs.Graph.code_inj, `Runner.Graphs.Graph.decoded, `Runner.Graphs.Graph.in_alphabet,
      `Runner.Graphs.Graph.Core.paths_lower, `Runner.Twelve.Mark.scaling, `Runner.Twelve.Cover.adj₁,
      `Runner.Twelve.Cover.adj₂, `Runner.Twelve.Cover.minimum, `Runner.Band.bound,
      `Runner.Band.pos, `Runner.Band.cont, `Runner.Band.const,
      `Runner.Band.add, `Runner.Band.sub, `Runner.Band.scale,
      `Runner.Band.shrink, `Runner.Band.sum, `Runner.avg_sum,
      `Runner.avg_const, `Runner.avg_add, `Runner.avg_sub,
      `Runner.avg_scale, `Runner.avg_nn, `Runner.avg_mono,
      `Runner.avg_congr, `Runner.avg_widen, `Runner.avg_chi,
      `Runner.Band.chi', `Runner.avg_share, `Runner.Twelve.Mark.chart,
      `Runner.Graphs.Graph.Core.many_codes, `Runner.Graphs.Graph.Core.doubling, `Runner.Graphs.Graph.Core.nonempty,
      `Runner.Separated.swap, `Runner.split_at, `Runner.Fine.swap] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Grid.side_cut, `Runner.Grid.one_side, `Runner.Twelve.Low.bounds,
      `Runner.Twelve.Stem.next, `Runner.Twelve.Stem.rootVal, `Runner.Twelve.Stem.integral,
      `Runner.Twelve.Stem.regular, `Runner.Twelve.Stem.plus_ne, `Runner.Twelve.Stem.minus_ne,
      `Runner.Twelve.Stem.depth_sum, `Runner.Twelve.Stem.nonneg, `Runner.Graphs.Controlled.growth,
      `Runner.Graphs.Graph.extract, `Runner.Graphs.subset_diffs, `Runner.Graphs.big_diff,
      `Runner.Grid.median, `Runner.Grid.side_loss, `Runner.Grid.choose_cut,
      `Runner.Grid.global, `Runner.rad_pos, `Runner.cell_pos,
      `Runner.cap_pos, `Runner.cap_le, `Runner.cap_le',
      `Runner.cap_eq, `Runner.reach_pos, `Runner.reach_small,
      `Runner.reach_anti, `Runner.inner_nn, `Runner.inner_lt,
      `Runner.node_eq, `Runner.node_shift, `Runner.node_same,
      `Runner.normalize_node, `Runner.node_dist, `Runner.node_short,
      `Runner.node_at, `Runner.peg_dist, `Runner.outside_joint,
      `Runner.outside_bound, `Runner.outside_prod, `Runner.outside_band,
      `Runner.outside_at, `Runner.outside_all, `Runner.outside_cap,
      `Runner.owner_cost, `Runner.outside_cost, `Runner.outside_total,
      `Runner.Twelve.chart_ready, `Runner.Twelve.off_gain, `Runner.prime_sweep,
      `Runner.small_eq, `Runner.small_mem, `Runner.small_card,
      `Runner.fee_Band, `Runner.peg_deriv, `Runner.peg_inj,
      `Runner.fee_identity, `Runner.fee_image, `Runner.fee_half,
      `Runner.avg_join, `Runner.boundary_next, `Runner.boundary_last,
      `Runner.fee_one, `Runner.fee_band_speed, `Runner.fee_speed,
      `Runner.tests, `Runner.costs, `Runner.wastes,
      `Runner.densities, `Runner.corrections, `Runner.psums] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.ptot, `Runner.within_reach, `Runner.standing,
      `Runner.has_active, `Runner.at_edge, `Runner.peg_own,
      `Runner.diff_meet, `Runner.Twelve.low_cost, `Runner.Twelve.low_loss,
      `Runner.Twelve.other_loss, `Runner.Twelve.log_three, `Runner.Twelve.root_bound,
      `Runner.Twelve.arch_combined, `Runner.row_mem, `Runner.blanket_mem,
      `Runner.row_upper, `Runner.blanket_upper, `Runner.blanket_grow,
      `Runner.damp_nn, `Runner.ps_nn, `Runner.damp_pos,
      `Runner.damp_lt, `Runner.ps_lt, `Runner.basic_nn,
      `Runner.basic_le, `Runner.discount_range, `Runner.damp6,
      `Runner.damp18, `Runner.ps3, `Runner.damp_small,
      `Runner.ps_small, `Runner.price_good, `Runner.cross_mono,
      `Runner.gate_check, `Runner.sweep_upper, `Runner.strip_bound,
      `Runner.into_strip, `Runner.fees_band, `Runner.fee_total,
      `Runner.into_pass, `Runner.time_cover, `Runner.handoff,
      `Runner.exposure, `Runner.budget_few, `Runner.cross_far,
      `Runner.far_cube, `Runner.budget_far, `Runner.budget_all,
      `Runner.power_sum_from, `Runner.short_sum_ps, `Runner.summable_ps,
      `Runner.tsum_ps, `Runner.one_add_sum_prod, `Runner.prod_correction,
      `Runner.euler_bound, `Runner.prime_tail, `Runner.prod_mono_set,
      `Runner.waste_nn, `Runner.price_ge, `Runner.price_prod,
      `Runner.waste_small, `Runner.deletion_budget, `Runner.density_total,
      `Runner.tariff_range, `Runner.face_range, `Runner.bonus_ge,
      `Runner.hurdle_nn, `Runner.pay_nn, `Runner.swap_pay,
      `Runner.mask_range, `Runner.mask_red, `Runner.initial_entry] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Flat.extend, `Runner.State.start, `Runner.State.more,
      `Runner.best_in, `Runner.optimize, `Runner.density_ge,
      `Runner.density_part, `Runner.factors_sub, `Runner.factors_mono,
      `Runner.raise_range, `Runner.sieve_range, `Runner.sieve_total,
      `Runner.unit_forced, `Runner.sieve_meets, `Runner.mask_product,
      `Runner.local_pay, `Runner.raise_gain, `Runner.Win.level_grid,
      `Runner.Win.layer, `Runner.Win.rule, `Runner.local_loss,
      `Runner.Win.medians, `Runner.Win.retain, `Runner.anchor_pos,
      `Runner.anchor_here, `Runner.anchor_out, `Runner.clean_red,
      `Runner.State.flip, `Runner.anchor_pack, `Runner.factor_pos,
      `Runner.gain_nn, `Runner.thickness_pos, `Runner.pay_bound,
      `Runner.total_initial, `Runner.State.locate, `Runner.Win.kept_norm,
      `Runner.start_win, `Runner.extract, `Runner.mem_rev,
      `Runner.rev_rev, `Runner.rev_sub, `Runner.sum_rev,
      `Runner.mem_hood, `Runner.hood_sub, `Runner.co_ge,
      `Runner.co_pos, `Runner.thickness_eq, `Runner.thickness_ge,
      `Runner.thick_swap, `Runner.deg_pos, `Runner.row_sum_links,
      `Runner.row_sum_bound, `Runner.rect_prod_total, `Runner.norm_nn,
      `Runner.norm_four, `Runner.norm_half, `Runner.schur_pair,
      `Runner.grid_schur, `Runner.Pane.Proper.lower, `Runner.Pane.Proper.upper,
      `Runner.Pane.Proper.width, `Runner.Pane.Proper.en, `Runner.co_div,
      `Runner.co_div', `Runner.co_cross, `Runner.co_ne,
      `Runner.part_pos, `Runner.part_le, `Runner.part_unsat,
      `Runner.pane_swap, `Runner.pane_len, `Runner.len_unsat] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.pane_proper, `Runner.pane_energy, `Runner.pane_floor,
      `Runner.pane_min, `Runner.floor_pos, `Runner.band_mem,
      `Runner.band_card, `Runner.rect.flip, `Runner.rect.neighbor,
      `Runner.pair_inj, `Runner.rect.degree_le, `Runner.pitch_swap,
      `Runner.pitch_pos, `Runner.pitch_eq, `Runner.pitch_eq',
      `Runner.pitch_node, `Runner.gap_eq, `Runner.pitch_rad,
      `Runner.pitch_reach, `Runner.pitch_inner, `Runner.span_core,
      `Runner.gap_restrict, `Runner.gap_shift, `Runner.step_back,
      `Runner.Pane.bill_in, `Runner.Pane.bill_out, `Runner.Pane.Proper.bill_bounds,
      `Runner.Pane.Proper.bill_band, `Runner.Pane.Proper.clip_bounds, `Runner.Pane.Proper.clip_band,
      `Runner.Pane.Proper.clip_small, `Runner.bank_pos, `Runner.label_zero,
      `Runner.bank_first, `Runner.bank_mem, `Runner.quote_nn,
      `Runner.price_nn, `Runner.quote_sum, `Runner.price_sum,
      `Runner.rate_band, `Runner.rate_nn, `Runner.step_paid,
      `Runner.inv_sqrt_step, `Runner.wei_nn, `Runner.wei_pos,
      `Runner.sum_wei, `Runner.pressure_pos, `Runner.rect.short_neighbor,
      `Runner.rect.wide_row, `Runner.cred_le, `Runner.clip_dominated,
      `Runner.credit_price, `Runner.credit_avg, `Runner.dues_avg,
      `Runner.Band.right, `Runner.return_band, `Runner.rect.norm_full,
      `Runner.degree_factor, `Runner.rect.degree_prod, `Runner.row_inv,
      `Runner.through_rows, `Runner.group_le, `Runner.group_base,
      `Runner.group_cut, `Runner.rect.norm_thin, `Runner.Located.to_rect,
      `Runner.Extracted.edges, `Runner.rect.sides, `Runner.ninth_nn,
      `Runner.ninth_one, `Runner.ninth_pow, `Runner.gain_four] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.gain_cancel, `Runner.ninth_interp, `Runner.ninth_end,
      `Runner.before_sum, `Runner.base_row, `Runner.cut_row,
      `Runner.pass_plain, `Runner.pass_sieved, `Runner.before_band,
      `Runner.rebate_band, `Runner.avg_eq, `Runner.avg_id,
      `Runner.avg_line, `Runner.avg_dilate, `Runner.chi_prod,
      `Runner.avg_cross, `Runner.avg_crop, `Runner.Band.restrict,
      `Runner.Band.ratio, `Runner.avg_div, `Runner.avg_mul,
      `Runner.avg_zero, `Runner.avg_const_le, `Runner.avg_ge_const,
      `Runner.all_edges, `Runner.Extracted.kept_four, `Runner.Extracted.plain,
      `Runner.Extracted.rect_ineq, `Runner.rect_bound, `Runner.Rational.slot_top,
      `Runner.Rational.cut_ge, `Runner.Rational.slot_in, `Runner.Rational.log_slots,
      `Runner.Rational.layer_gain, `Runner.Rational.Reads.floor_gain, `Runner.Pane.Proper.avg_eq,
      `Runner.Pane.transformed, `Runner.place_band, `Runner.profile_band,
      `Runner.harmonic_formula, `Runner.place_nn, `Runner.place_inside,
      `Runner.place_outside, `Runner.pulse_nn, `Runner.edge_scale_bound,
      `Runner.narrow_bound, `Runner.Tame.comp, `Runner.Tame.const,
      `Runner.Tame.add, `Runner.Tame.sub, `Runner.Tame.mul,
      `Runner.Tame.scale, `Runner.Tame.div, `Runner.Tame.absval,
      `Runner.Tame.of_chi, `Runner.Tame.sum, `Runner.Tame.band,
      `Runner.Tame.left, `Runner.Tame.right, `Runner.Tame.integrate,
      `Runner.avg_swap, `Runner.avg_error, `Runner.avg_translate,
      `Runner.turn_translate, `Runner.turn_subtract, `Runner.vecH_step,
      `Runner.vecH_small, `Runner.window_mem, `Runner.window_small,
      `Runner.window_mid, `Runner.window_large, `Runner.loss_range] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.window_one, `Runner.window_loss, `Runner.pulse_loss,
      `Runner.Rational.powers_nn, `Runner.Rational.prime_log_sum, `Runner.Rational.prime_log_le,
      `Runner.Rational.charge_le, `Runner.Trio.read, `Runner.Trio.Reads.replace,
      `Runner.Trio.Reads.change, `Runner.Trio.Reads.add, `Runner.Trio.Reads.sub,
      `Runner.Trio.Reads.scale, `Runner.Trio.Reads.times, `Runner.Trio.Reads.div,
      `Runner.Trio.Reads.const, `Runner.Trio.Reads.sum, `Runner.Trio.Reads.le,
      `Runner.Trio.Reads.nn, `Runner.Trio.Reads.translate, `Runner.Trio.Observed.linear,
      `Runner.Trio.Observed.gain, `Runner.Trio.Observed.cost, `Runner.Trio.Observed.bound,
      `Runner.Trio.base_anti, `Runner.Trio.moment_transfer, `Runner.loss_meas,
      `Runner.loss_high, `Runner.Pane.Proper.bounds, `Runner.Pane.Proper.def_nn,
      `Runner.Pane.Proper.def_band, `Runner.Pane.Proper.tax_eq, `Runner.Pane.Proper.tax_nn,
      `Runner.Pane.Proper.tax_le, `Runner.Pane.Proper.low_cost, `Runner.Pane.Proper.split,
      `Runner.Pane.Proper.ends, `Runner.Pane.gt_one, `Runner.Pane.Proper.ends_half,
      `Runner.Pane.Proper.frac_low, `Runner.Pane.Proper.frac_high, `Runner.Pane.Proper.frac,
      `Runner.Pane.Proper.frac_half, `Runner.Pane.Proper.low_nn, `Runner.Pane.Proper.high_nn,
      `Runner.Pane.Proper.left_lt, `Runner.Pane.Proper.right_lt, `Runner.Rational.floor_credit,
      `Runner.Rational.local_scalar, `Runner.Rational.log_fact, `Runner.Rational.total_scalar,
      `Runner.Pane.Proper.large, `Runner.Pane.Proper.lo_cut, `Runner.Pane.Proper.peak_cut,
      `Runner.Pane.Proper.upper_lowerBound, `Runner.Rational.gamma_nn, `Runner.Rational.window_entropy,
      `Runner.Rational.real_credit, `Runner.Pane.ramp_band, `Runner.Pane.Proper.ramp_all,
      `Runner.Pane.Proper.ramp_low, `Runner.Pane.Proper.ramp_high, `Runner.Pane.Proper.clip_middle,
      `Runner.Pane.Proper.fraction_nn, `Runner.Pane.Proper.fraction_leak, `Runner.Rational.wedge_mul,
      `Runner.Rational.eucl_nn, `Runner.Rational.eucl_sq, `Runner.Rational.wedge_area,
      `Runner.Rational.Frame.on_mark, `Runner.Rational.Frame.wedge_act, `Runner.Rational.Frame.len_nn] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Rational.Frame.area_bound, `Runner.Rational.Frame.mark_bound, `Runner.Rational.Frame.mark_pos,
      `Runner.Rational.Frame.len_pos, `Runner.Rational.same_line, `Runner.pace_pos,
      `Runner.pace_nn, `Runner.flow_nn, `Runner.flow_mono,
      `Runner.flow_cont, `Runner.flow_target, `Runner.load_formula,
      `Runner.load_nn, `Runner.levy_nn, `Runner.levy_swap,
      `Runner.paid_nn, `Runner.paid_self, `Runner.load_row,
      `Runner.load_total, `Runner.midway_exists, `Runner.Midway.kpos,
      `Runner.Midway.self_le, `Runner.Midway.diagonal, `Runner.Midway.cores,
      `Runner.Rational.Profile.mass_bounds, `Runner.Rational.Profile.weight_nn, `Runner.Rational.Profile.Flags.beyond,
      `Runner.Rational.Profile.Flags.total, `Runner.rate_upper, `Runner.avg_before,
      `Runner.avg_totalBefore, `Runner.Midway.before, `Runner.Midway.expand,
      `Runner.Midway.lower, `Runner.Midway.saving, `Runner.zero_lattice,
      `Runner.Lattice.on, `Runner.Lattice.floorLabel, `Runner.integer_count,
      `Runner.pulse_eq, `Runner.pulse_count, `Runner.pulse_estimate,
      `Runner.pulse_basic, `Runner.Lattice.pulse_le, `Runner.Rational.reserve,
      `Runner.Rational.Profile.weighted_height, `Runner.Rational.Profile.stable_estimate, `Runner.Rational.Profile.stable_weight,
      `Runner.Rational.WittData.kill, `Runner.Rational.WittData.sat, `Runner.Rational.WittData.unit,
      `Runner.leak_nn, `Runner.return_eq, `Runner.gain_lower,
      `Runner.cutbound, `Runner.return_band_row, `Runner.Midway.row_gain,
      `Runner.Midway.rebate, `Runner.Midway.sieve, `Runner.Rational.Profile.Budget.determinant,
      `Runner.Rational.Profile.Budget.line, `Runner.Rational.Profile.Budget.weight_le, `Runner.Rational.WittData.power,
      `Runner.Rational.WittData.bracket, `Runner.Rational.contact, `Runner.Rational.completeFlag,
      `Runner.Rational.WittData.first, `Runner.Rational.WittData.reading, `Runner.harmonic_pos,
      `Runner.harmonic_ge, `Runner.harmonic_le, `Runner.score_range] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.score_dom, `Runner.Pane.Proper.capture, `Runner.Pane.Proper.score,
      `Runner.pair_ratio, `Runner.harmonic_len, `Runner.score_pair,
      `Runner.Rational.Profile.collinear, `Runner.Rational.Profile.Stable.every, `Runner.Rational.Profile.exists_second,
      `Runner.Pane.Proper.solid, `Runner.co_double, `Runner.solid_ratio,
      `Runner.solid_C, `Runner.solid_pair, `Runner.bump_nn,
      `Runner.Midway.bump_bound, `Runner.sum_bit, `Runner.colored,
      `Runner.same_lower, `Runner.same_shade, `Runner.into_remote,
      `Runner.color_dichotomy, `Runner.remote_count, `Runner.Midway.color_count,
      `Runner.Rational.Pivots.reads, `Runner.far_empty, `Runner.far_graph,
      `Runner.far_232, `Runner.sharp_30, `Runner.Midway.flat_error,
      `Runner.Midway.flat_bound, `Runner.invMass_nn, `Runner.invMass_unbounded,
      `Runner.sum_dvd, `Runner.sum_both_dvd, `Runner.prime_cov,
      `Runner.prime_var, `Runner.mark_spread, `Runner.mark_count,
      `Runner.rich_count, `Runner.mem_spans, `Runner.spans_card,
      `Runner.cycle_dvd, `Runner.cycle_pos, `Runner.atypical_count,
      `Runner.pulse_integral, `Runner.pulse_integral_large, `Runner.lowPairs_sum,
      `Runner.high_peak, `Runner.Lattice.pulse_integral, `Runner.Rational.r_area,
      `Runner.Rational.scalar_eq, `Runner.block_nn, `Runner.Midway.split_blocks,
      `Runner.Midway.mid_le, `Runner.mid_bit, `Runner.Midway.outside_middle,
      `Runner.two_cost_sq, `Runner.Midway.concentration, `Runner.boxLimit_pos,
      `Runner.keptLimit_pos, `Runner.lowPairs_subset, `Runner.lowPairs_box,
      `Runner.Extracted.thin_center, `Runner.Extracted.dense, `Runner.Rational.Profile.charges,
      `Runner.Rational.PInput.specialize, `Runner.mark_split, `Runner.residual_bounds,
      `Runner.typical_count, `Runner.Lattice.pulse_total, `Runner.core_grow] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.avg_line0, `Runner.short_cover_avg, `Runner.light_total,
      `Runner.small_column, `Runner.not_good_bit, `Runner.choose_edge,
      `Runner.peak_ratio, `Runner.denominator_pos, `Runner.floor_ratio,
      `Runner.ratio_up, `Runner.ratio_down, `Runner.Gauge.c_lt,
      `Runner.Gauge.Tpos, `Runner.Gauge.Hpos, `Runner.Gauge.dpos,
      `Runner.Gauge.c_interval, `Runner.stretch_one, `Runner.stretch_pos,
      `Runner.short_normalize, `Runner.short_budget, `Runner.short_cover,
      `Runner.rotor_mod, `Runner.rotor_cop, `Runner.sum_mult_index,
      `Runner.sum_shift_index, `Runner.cop_congr, `Runner.good_shift,
      `Runner.propn_tau, `Runner.tauDiv_pos, `Runner.actions_large,
      `Runner.lift_rotor, `Runner.order_spec, `Runner.order_eq_iff,
      `Runner.order_congr, `Runner.order_mult, `Runner.sum_order_mult,
      `Runner.area_long, `Runner.area_stretch, `Runner.mem_hits,
      `Runner.hits_stretch, `Runner.corridor_upper, `Runner.corridor_mem,
      `Runner.Gauge.ratio_box, `Runner.mask_diag, `Runner.leak_row,
      `Runner.leak_middle, `Runner.lost_pair, `Runner.Located.flip,
      `Runner.Located.factor, `Runner.vertex, `Runner.packet_of_edge,
      `Runner.bundle_pos, `Runner.dense_packet, `Runner.lane_cost,
      `Runner.lanes_cost, `Runner.mem_lanes, `Runner.block_mono,
      `Runner.weight_pairs, `Runner.loss_sum, `Runner.Gauge.restore,
      `Runner.normalized_restore, `Runner.cut_positive, `Runner.Gauge.estimate,
      `Runner.rootC_norm, `Runner.rootC_add, `Runner.rootC_neg,
      `Runner.rootC_one, `Runner.rootC_congr, `Runner.rootC_mod,
      `Runner.rootC_scale, `Runner.rootC_primitive, `Runner.rootC_total] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.lane_of_hit, `Runner.packet_cheap, `Runner.waves_range,
      `Runner.waves_congr, `Runner.waves_reduce, `Runner.waves_whole,
      `Runner.waves_cancel, `Runner.multiple_prefix, `Runner.charge_pos,
      `Runner.weight_scale, `Runner.Gauge.estimate_weight, `Runner.weight_contradiction,
      `Runner.overhead_nn, `Runner.mem_progression, `Runner.FewMultiples.sub,
      `Runner.FewMultiples.shrink, `Runner.quotient_multiple, `Runner.packet_tall,
      `Runner.SizeClass.license, `Runner.SizeClass.limit, `Runner.from_rows,
      `Runner.PanelOK.reject, `Runner.rotor_size, `Runner.constrained_period,
      `Runner.constrained_shift, `Runner.constrained_zero, `Runner.constrained_norm,
      `Runner.waves_block, `Runner.Lattice.sub, `Runner.union_hits,
      `Runner.surv_delete, `Runner.delete_cheap, `Runner.reduce_pairs,
      `Runner.row232_0, `Runner.row232_1, `Runner.row232_2,
      `Runner.row232_3, `Runner.row232_4, `Runner.row232_5,
      `Runner.row232_6, `Runner.row232_7, `Runner.row232_8,
      `Runner.row232_9, `Runner.row232_10, `Runner.row232_11,
      `Runner.row232_12, `Runner.row232_13, `Runner.row232_14,
      `Runner.row232_15, `Runner.row30_0, `Runner.row30_1,
      `Runner.row30_2, `Runner.row30_3, `Runner.row30_4,
      `Runner.row30_5, `Runner.row30_6, `Runner.row30_7,
      `Runner.row30_8, `Runner.row30_9, `Runner.row30_10,
      `Runner.row30_11, `Runner.row30_12, `Runner.row30_13,
      `Runner.row30_14, `Runner.row30_15, `Runner.screened_block,
      `Runner.two_pow_le_tau, `Runner.rotor_bound, `Runner.gauge232,
      `Runner.panel232, `Runner.gauge30, `Runner.panel30] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.sector_shift, `Runner.sector_bound, `Runner.red_top,
      `Runner.sector_split, `Runner.stable_bound, `Runner.tau_subpoly,
      `Runner.divBudget_one, `Runner.divBudget_pos, `Runner.tau_square,
      `Runner.min_mix, `Runner.sectorCost_le, `Runner.margin_strict,
      `Runner.width_remainder, `Runner.uniform_survival, `Runner.uniform_turn,
      `Runner.uniform_gap, `Runner.red_project, `Runner.projection_period,
      `Runner.projection_size, `Runner.surcharge_nn, `Runner.delay_one,
      `Runner.attenuate, `Runner.projection_delay, `Runner.lift_energy,
      `Runner.wave_cost, `Runner.cross_stable, `Runner.mixed_waves,
      `Runner.Labels.mean_nn, `Runner.Labels.mean_le, `Runner.charAvg_zero,
      `Runner.charAvg_stable, `Runner.char_orth, `Runner.rotateSum,
      `Runner.char_totals, `Runner.Labels.parseval, `Runner.product_pitch,
      `Runner.aligned_swap, `Runner.pairRate_swap, `Runner.aligned_meets,
      `Runner.aligned_unique, `Runner.pairRate_row, `Runner.pairRate_bounds,
      `Runner.coupling_char, `Runner.coupled_orth, `Runner.coupled_terms,
      `Runner.pairRate_inversion, `Runner.prefix_formula, `Runner.label_discrepancy,
      `Runner.mem_window, `Runner.window_error, `Runner.mem_positiveWindow,
      `Runner.window_split, `Runner.window_caps, `Runner.window_card,
      `Runner.positive_discrepancy, `Runner.window_discrepancy, `Runner.windowCost_pos,
      `Runner.windowCost_flip, `Runner.window_bound, `Runner.high_pos,
      `Runner.red_scale, `Runner.high_scale, `Runner.divide_red,
      `Runner.column_inj, `Runner.column_box, `Runner.column_count,
      `Runner.column_rate, `Runner.Tile.len_nn, `Runner.Tile.period_meas,
      `Runner.Tile.bar_tame, `Runner.Tile.tame, `Runner.Tile.per] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Tile.test_unit, `Runner.Tile.localize, `Runner.Tile.test_mean,
      `Runner.join_dvd, `Runner.join_count, `Runner.join_cost,
      `Runner.surcharge_square, `Runner.delay_eighth, `Runner.Tile.fits.len_le,
      `Runner.Tile.fits.either, `Runner.Tile.fits.small, `Runner.Tile.fits.short,
      `Runner.Tile.fits.abs, `Runner.Tile.fits.endpoints, `Runner.Tile.shift_unique,
      `Runner.site_unit, `Runner.divisorSum_nn, `Runner.delayBudget_one,
      `Runner.delayBudget_pos, `Runner.surcharge_sum, `Runner.surcharge_estimate,
      `Runner.delay_moment, `Runner.labelSet_mem, `Runner.aligned_eq,
      `Runner.aligned_lift, `Runner.offset_lift, `Runner.site_equal,
      `Runner.near_index, `Runner.off_diagonal, `Runner.delay_nn,
      `Runner.pairDelay_nn, `Runner.pairDelay_two, `Runner.meanBudget_pos,
      `Runner.mean_from_eight, `Runner.lowPairs_rev, `Runner.lowPairs_card,
      `Runner.delay_mean, `Runner.near_offset, `Runner.offset_eq,
      `Runner.lift_distinct, `Runner.overlap_tame, `Runner.intersection_tame,
      `Runner.overlap_swap, `Runner.overlap_restrict, `Runner.overlap_lift,
      `Runner.stride_pos, `Runner.stride_large, `Runner.stride_grow,
      `Runner.stride_drop, `Runner.far_step, `Runner.far_induction,
      `Runner.far_estimate, `Runner.joint_swap, `Runner.joint_tame,
      `Runner.spread_tame, `Runner.joint_eq, `Runner.massAt_mean,
      `Runner.massAt_pair, `Runner.Placement.swap, `Runner.Placement.mpos,
      `Runner.Placement.kpos, `Runner.Placement.qpos, `Runner.Placement.gpos,
      `Runner.Placement.span_pos, `Runner.Placement.span_cap, `Runner.Placement.one_side,
      `Runner.Placement.both, `Runner.Placement.height_length, `Runner.Placement.product_length,
      `Runner.restrict_window, `Runner.slice_tame, `Runner.slice_spread] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.fixed_label, `Runner.fixed_slice_error, `Runner.fixed_error,
      `Runner.fixed_min_error, `Runner.shift_tame, `Runner.change_slide,
      `Runner.slide_intersection, `Runner.sweepRate_tame, `Runner.slide_spread,
      `Runner.sweep_label, `Runner.sweep_error, `Runner.slide_error,
      `Runner.Step.top, `Runner.Step.double, `Runner.Step.small_d,
      `Runner.Step.bound, `Runner.Step.currency, `Runner.Step.span_le,
      `Runner.Step.diff, `Runner.Step.expectation, `Runner.Step.dilate,
      `Runner.spanAt_swap, `Runner.shift_nn, `Runner.shift_swap,
      `Runner.shift_fixed, `Runner.shift_positive, `Runner.shift_general,
      `Runner.tileBudget_pos, `Runner.shift_cost, `Runner.scale_large,
      `Runner.power_transfer, `Runner.tariff_covers, `Runner.shift_estimate,
      `Runner.total_tariff, `Runner.total_error, `Runner.choose_tolerance,
      `Runner.Tame.by_time, `Runner.Tame.time_mean, `Runner.scan_add,
      `Runner.scan_sub, `Runner.scan_scale, `Runner.scan_sum,
      `Runner.Step.mean_free, `Runner.Step.scan_const, `Runner.Step.mono,
      `Runner.mem_slots, `Runner.sum_slots, `Runner.flash_readable,
      `Runner.Readable.single_tame, `Runner.Readable.distinct_tame, `Runner.single_scan,
      `Runner.distinct_scan, `Runner.totalMass_eq, `Runner.flash_single,
      `Runner.joint_centered, `Runner.flash_atom, `Runner.slide_sum,
      `Runner.slide_scale, `Runner.joint_components, `Runner.mixed_formula,
      `Runner.Setup.mpos, `Runner.Setup.kpos, `Runner.FitsAll.len_le,
      `Runner.decorrelate, `Runner.in_six, `Runner.sum_six,
      `Runner.markTimes, `Runner.Tile.part_nn, `Runner.Tile.part_le,
      `Runner.Tile.part_of_pos, `Runner.Tile.part_zero, `Runner.Tile.part_full] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Tile.left_front, `Runner.Tile.front_right, `Runner.Tile.left_back,
      `Runner.Tile.back_right, `Runner.Tile.patch_inside, `Runner.Tile.patch_len,
      `Runner.Tile.Inside.len_le, `Runner.Tile.Inside.fits, `Runner.Tile.Inside.trans,
      `Runner.Tile.Inside.refl, `Runner.Tile.test_bit, `Runner.Tile.test_nn,
      `Runner.Tile.test_le, `Runner.Tile.Inside.test, `Runner.Tile.part_close,
      `Runner.Tile.patch_close, `Runner.Tile.expand_inside, `Runner.Tile.contract_inside,
      `Runner.Tile.expand_width, `Runner.Tile.contract_width, `Runner.Tile.expand_covers,
      `Runner.Tile.contract_covered, `Runner.Tile.test_eq, `Runner.Tile.separated,
      `Runner.Tile.chop, `Runner.Tile.before_len, `Runner.Tile.after_len,
      `Runner.Tile.slide_before, `Runner.Tile.slide_after, `Runner.Tile.patch_cont,
      `Runner.varying_tame, `Runner.moving_readable, `Runner.FitsAll.patches,
      `Runner.FitsAll.outer, `Runner.FitsAll.inner, `Runner.Layout.light_nn,
      `Runner.Layout.mass_nn, `Runner.Layout.mass_sub, `Runner.Layout.target_le,
      `Runner.Layout.upper_le, `Runner.Layout.upper_error, `Runner.Layout.lower_error,
      `Runner.Layout.upper, `Runner.Layout.lower, `Runner.BoundsRow.mean,
      `Runner.BoundsRow.pair, `Runner.moving_mean, `Runner.Tile.before_test,
      `Runner.Tile.after_test, `Runner.Tile.first_time, `Runner.Tile.last_time,
      `Runner.Tile.middle_time, `Runner.Tile.test_moved, `Runner.Tile.apart,
      `Runner.Tile.outside, `Runner.Tile.tick_bit, `Runner.Tile.tick_nn,
      `Runner.Tile.tick_total, `Runner.pair_increase, `Runner.Layout.lower_le,
      `Runner.moving_moment, `Runner.Setup.short, `Runner.moving_tick,
      `Runner.tally_tame, `Runner.Layout.moving_bit, `Runner.Layout.tallies,
      `Runner.Layout.exclusive, `Runner.Layout.diagonal, `Runner.Layout.factorial,
      `Runner.load_tame, `Runner.load_per, `Runner.occupied_meas] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.load_avg, `Runner.Layout.excess_eq, `Runner.Layout.over_tame,
      `Runner.Layout.over_mean, `Runner.left_view, `Runner.middle_view,
      `Runner.right_view, `Runner.Layout.calibrate, `Runner.Layout.triple_range,
      `Runner.mass_by_piece, `Runner.profile_formula, `Runner.profile_total,
      `Runner.Column.form_eq, `Runner.Column.diag_eq, `Runner.Column.factorial_eq,
      `Runner.Column.tuple, `Runner.Column.small, `Runner.Column.small₁,
      `Runner.Column.small₂, `Runner.Column.small₃, `Runner.Column.nonnegCounts,
      `Runner.Column.Certified.ineq, `Runner.Column.Certified.estimate, `Runner.Column.psd₁,
      `Runner.Column.certified₁, `Runner.Column.psd₂, `Runner.Column.certified₂,
      `Runner.Column.psd₃, `Runner.Column.certified₃, `Runner.certificates,
      `Runner.corr_tame, `Runner.cross_tame, `Runner.scan_contract,
      `Runner.Column.Certified.at_sample, `Runner.Column.Certified.average, `Runner.six_sum_le,
      `Runner.contractQ.scale, `Runner.contractQ.error, `Runner.tinyStep_pos,
      `Runner.tinyStep_le, `Runner.layout_bound_at, `Runner.layout_bound,
      `Runner.onGrid.node, `Runner.onGrid.period, `Runner.onGrid.congr,
      `Runner.Lattice.perm, `Runner.slowest.congr, `Runner.selector_eq,
      `Runner.Lattice.labels, `Runner.Lattice.budget, `Runner.carriers_pos,
      `Runner.carriers_inj, `Runner.Few.carriers_scale, `Runner.slowest_unique,
      `Runner.deck_at, `Runner.Lattice.layout, `Runner.Lattice.deck_budget,
      `Runner.grid_min, `Runner.Lattice.to_site, `Runner.Lattice.retains,
      `Runner.Lattice.area_recover, `Runner.inner_anti, `Runner.radius_for_deck,
      `Runner.inner_mass, `Runner.core_layout, `Runner.trivial_survival,
      `Runner.Graphs.scalar_projection, `Runner.Graphs.pin_error, `Runner.Graphs.hue_mem,
      `Runner.sparse_pairs, `Runner.sparse_finite, `Runner.Graphs.large_fibre] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Graphs.related_add, `Runner.Graphs.related_reverse, `Runner.Graphs.related_small,
      `Runner.Graphs.related_zero, `Runner.eventual_nat_bound, `Runner.sparse_uniform,
      `Runner.sparse_survival, `Runner.Graphs.matching, `Runner.Graphs.difference_lift,
      `Runner.Graphs.model_exists, `Runner.ValGap.sub, `Runner.ValGap.weaken,
      `Runner.ord_pow, `Runner.Powers.gap, `Runner.ValGap.sep,
      `Runner.halfIndex_pos, `Runner.halfIndex_ord, `Runner.halfIndex_sq,
      `Runner.ord_quotient, `Runner.ValGap.compress, `Runner.ValGap.bound,
      `Runner.ValGap.few, `Runner.level_mem, `Runner.ValGap.level,
      `Runner.ValGap.count_ranksAt, `Runner.index_eq, `Runner.code_pos,
      `Runner.code_ord, `Runner.index_inc, `Runner.code_inj,
      `Runner.ValGap.diff, `Runner.ValGap.red_code, `Runner.rankHeight_pos,
      `Runner.ValGap.high_code, `Runner.Graphs.Model.linear, `Runner.Graphs.Model.step,
      `Runner.Graphs.Model.oriented, `Runner.gap_thin, `Runner.gap_two_survival,
      `Runner.gap_two, `Runner.square_speeds, `Runner.primeSet,
      `Runner.pack_full, `Runner.Thick.portion, `Runner.split_exists,
      `Runner.Graphs.phase_nat, `Runner.Graphs.phase_add, `Runner.Graphs.phase_neg,
      `Runner.Graphs.phase_zero, `Runner.Graphs.phase_norm, `Runner.Graphs.phase_total,
      `Runner.Graphs.amp_nn, `Runner.Graphs.amp_at_zero, `Runner.Graphs.amp_pairs,
      `Runner.Graphs.amp_sum, `Runner.Twelve.SumData.pa, `Runner.Twelve.SumData.total_pos,
      `Runner.Twelve.SumData.orders, `Runner.Twelve.SumData.local_bound, `Runner.Rational.prim.pivot,
      `Runner.Rational.row_again, `Runner.Rational.div_pos_row, `Runner.Rational.div_prim,
      `Runner.Rational.mult_size, `Runner.Rational.size_pos, `Runner.Rational.mult_pair,
      `Runner.Rational.mult_wedge, `Runner.Rational.mult_len, `Runner.Rational.eucl_two,
      `Runner.Graphs.strip, `Runner.Graphs.Primitive.thick, `Runner.Trio.token_inj] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Trio.square_count, `Runner.Trio.edge_count, `Runner.Trio.room_count,
      `Runner.Sectors.Active.ge, `Runner.Sectors.Active.le, `Runner.Sectors.Active.pos,
      `Runner.Sectors.cubePart_pos, `Runner.Sectors.res_pos, `Runner.Sectors.ord_res,
      `Runner.Sectors.ord_cubePart, `Runner.Sectors.res_three, `Runner.Sectors.res_scales,
      `Runner.Sectors.res_four, `Runner.Directions.lead_pos, `Runner.Directions.tail_pos,
      `Runner.Directions.lead_ord, `Runner.Directions.tail_ord, `Runner.Directions.pieces_exact,
      `Runner.Twelve.Coeff.threshold, `Runner.Twelve.Coeff.represents, `Runner.Twelve.Coeff.weighted,
      `Runner.Graphs.amp_pair_codes, `Runner.Graphs.fourth_expand, `Runner.Graphs.missing,
      `Runner.Graphs.large_size, `Runner.Directions.toll_nn, `Runner.Directions.fee_nn,
      `Runner.Directions.fee_box, `Runner.Directions.toll_bound, `Runner.Directions.rebuild_fee,
      `Runner.Twelve.on_support, `Runner.Twelve.total_extra, `Runner.Twelve.fibre_estimate,
      `Runner.Rational.Chart.identity, `Runner.Rational.Chart.normalized, `Runner.Rational.Chart.prime_link,
      `Runner.Trio.drop_step, `Runner.Trio.full_shell, `Runner.Trio.high_shells,
      `Runner.Trio.high_tail, `Runner.Trio.root_tail, `Runner.Sectors.mark_change,
      `Runner.Sectors.bit_bound, `Runner.Sectors.zero_gap, `Runner.Twelve.Coeff.log_nat,
      `Runner.Twelve.Coeff.derivative, `Runner.Twelve.Coeff.removeScale, `Runner.Twelve.Coeff.allows,
      `Runner.Graphs.in_four, `Runner.Graphs.phase_near, `Runner.Directions.make_leaf,
      `Runner.Directions.Leaf.dpos, `Runner.Directions.Leaf.rpos, `Runner.Directions.Leaf.rp,
      `Runner.Directions.Leaf.tag_ne, `Runner.Directions.Leaf.row_ne, `Runner.Directions.Leaf.tag_size,
      `Runner.Directions.Leaf.factor, `Runner.Directions.Leaf.reserve_power, `Runner.Sectors.free_repair,
      `Runner.Sectors.local_bill, `Runner.Sectors.local_payment, `Runner.Sectors.cut_strict,
      `Runner.Sectors.decode, `Runner.Directions.in_box, `Runner.Directions.thick_sum,
      `Runner.Trio.World.kp, `Runner.Trio.World.kpos, `Runner.Trio.World.k_nonneg,
      `Runner.Trio.World.B1, `Runner.Trio.World.B_pos, `Runner.Trio.World.L1] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Trio.World.L_pos, `Runner.Trio.World.Rbp, `Runner.Trio.World.tb,
      `Runner.Trio.World.tκ, `Runner.Trio.World.kbp, `Runner.Trio.World.Kbp,
      `Runner.Trio.World.Nval, `Runner.Trio.World.Lb, `Runner.Trio.World.Np,
      `Runner.Trio.World.Nk, `Runner.Trio.World.Rp, `Runner.Trio.World.R1,
      `Runner.Trio.World.big, `Runner.Trio.World.BR, `Runner.Trio.World.BR',
      `Runner.Trio.World.Rk, `Runner.Trio.World.Rk', `Runner.Trio.World.neighborhood,
      `Runner.Trio.World.to_radius, `Runner.Trio.World.to_size, `Runner.Trio.World.beyond_size,
      `Runner.Trio.World.beyond_radius, `Runner.Trio.primes_initial, `Runner.Trio.multiplier_pos,
      `Runner.Trio.initial_count, `Runner.Trio.multiplier_size, `Runner.Trio.multiplier_allowance,
      `Runner.Trio.multiplier_dvd, `Runner.Trio.primes362, `Runner.Twelve.Coeff.makeStem,
      `Runner.Directions.tiles_card, `Runner.Directions.tileAxis_mem, `Runner.Directions.tile_mem,
      `Runner.Directions.tileAxis_width, `Runner.Directions.same_tile, `Runner.Sectors.repair_orders,
      `Runner.Sectors.removeOrd, `Runner.Sectors.addOrd, `Runner.Sectors.newOrd,
      `Runner.Sectors.bag_pos, `Runner.Sectors.resources_pos, `Runner.Sectors.ord_bag,
      `Runner.Sectors.ord_resources, `Runner.Sectors.Shields.eq_bit, `Runner.Sectors.read_word,
      `Runner.Graphs.digit_lt, `Runner.Graphs.digit_bounds, `Runner.Graphs.near_digit,
      `Runner.Graphs.bohr, `Runner.Directions.thick_count, `Runner.Directions.thick_small,
      `Runner.Graphs.plus_budget, `Runner.Graphs.spectrum_cap, `Runner.Graphs.bohr_budget,
      `Runner.Twelve.adjacent, `Runner.Twelve.reverseRatio, `Runner.Sectors.repair_factors,
      `Runner.Sectors.radical_pos, `Runner.Sectors.radical_ord, `Runner.Sectors.radical_size,
      `Runner.Sectors.radical_dvd, `Runner.Sectors.zone_prime, `Runner.Sectors.sector_dvd,
      `Runner.Directions.shared_factor, `Runner.Directions.collision_aux, `Runner.Directions.Cluster.sub,
      `Runner.Directions.Cluster.unique, `Runner.Directions.cost_ge, `Runner.Directions.ambient_pos,
      `Runner.Directions.ambient_nn, `Runner.Directions.frame_height, `Runner.Directions.scale_pos] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Directions.Room.up, `Runner.Directions.Room.exact_scale, `Runner.Directions.Room.scale_ge,
      `Runner.Directions.Room.scale_cap, `Runner.Directions.Room.span, `Runner.Directions.Room.log_scale,
      `Runner.high_swap, `Runner.high_same, `Runner.red_minimal,
      `Runner.red_tri, `Runner.high_tri, `Runner.high_gcd,
      `Runner.high_through_gcd, `Runner.Twelve.usingPair, `Runner.Twelve.fromPair,
      `Runner.Sectors.factor_nn, `Runner.Sectors.root_scale, `Runner.Sectors.sector_scale,
      `Runner.Graphs.len_ge, `Runner.Graphs.Controlled.generate, `Runner.Graphs.progressions,
      `Runner.Directions.Leaf.reframe, `Runner.Directions.independent, `Runner.Directions.length_bound,
      `Runner.Directions.exponent_lt, `Runner.Twelve.sixth, `Runner.Twelve.LowFibre.test,
      `Runner.Trio.correlate_symm, `Runner.Trio.shift_int, `Runner.Trio.clock_per,
      `Runner.Trio.Reads.whole, `Runner.Trio.Reads.clock, `Runner.Trio.mean_clock,
      `Runner.Trio.pulse_chi, `Runner.Trio.pulse_ok, `Runner.Trio.pulse_per,
      `Runner.Trio.pulse_upper, `Runner.Graphs.Controlled.many, `Runner.Graphs.Graph.progression,
      `Runner.Sectors.interval_bound, `Runner.Sectors.first_le, `Runner.Graphs.shrink_step,
      `Runner.Graphs.cast_size, `Runner.Graphs.hit_iff, `Runner.Graphs.difference,
      `Runner.Directions.adaptive, `Runner.Directions.survives, `Runner.Directions.charge_four,
      `Runner.Graphs.norm_inj, `Runner.Graphs.normalized_run, `Runner.Trio.gap_error,
      `Runner.Trio.common_label, `Runner.Trio.pulse_circle, `Runner.Trio.pair_one_side,
      `Runner.Trio.pair_reduced, `Runner.Trio.close_pair, `Runner.Twelve.Places.cancel,
      `Runner.Twelve.Places.best, `Runner.Twelve.highRate.transfer, `Runner.Sectors.shield_of_mem,
      `Runner.Sectors.shield_bound, `Runner.Sectors.sector_total, `Runner.Trio.mean_cast,
      `Runner.Trio.cmean_scale, `Runner.Trio.cmean_times, `Runner.Trio.cmean_sum,
      `Runner.Trio.spin_cont, `Runner.Trio.spin_int, `Runner.Trio.spin_norm,
      `Runner.Trio.spin_zero, `Runner.Trio.spin_turn, `Runner.Trio.spin_per] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Trio.spin_conj, `Runner.Trio.spin_neg, `Runner.Trio.spin_sub,
      `Runner.Trio.spin_add, `Runner.Trio.spin_at, `Runner.Trio.orthogonal,
      `Runner.Directions.owners_exist, `Runner.Directions.sum_owners, `Runner.Directions.one_order,
      `Runner.Directions.cluster_budget, `Runner.Trio.series_bound, `Runner.Trio.kernel_nn,
      `Runner.Trio.kernel_ok, `Runner.Trio.kernel_per, `Runner.Trio.kernel_even,
      `Runner.Trio.spin_chord, `Runner.Trio.spin_chord_lower, `Runner.Trio.series_geo,
      `Runner.Trio.kernel_point, `Runner.Trio.lift_bound, `Runner.Trio.per_lift,
      `Runner.Trio.grid_pulse, `Runner.Sectors.initial_sum, `Runner.Sectors.euler,
      `Runner.Twelve.OInput.specialize, `Runner.Trio.band_iff, `Runner.Trio.zero_mem_band,
      `Runner.Trio.diff_band, `Runner.Trio.hits_bounds, `Runner.Trio.weight_range,
      `Runner.Trio.weight_zero, `Runner.Trio.hits_cast, `Runner.Trio.series_sq,
      `Runner.Trio.kernel_expansion, `Runner.Sectors.cubic_envelope, `Runner.Sectors.quartic_envelope,
      `Runner.Trio.Listens.contra, `Runner.Trio.Listens.adapt, `Runner.Trio.Listens.tame,
      `Runner.Directions.height_control, `Runner.Directions.entry_fee, `Runner.Directions.regular_count,
      `Runner.Trio.Local.nn, `Runner.Trio.Local.le, `Runner.Trio.Layer.looser,
      `Runner.Trio.Local.looser, `Runner.Trio.Layer.sum, `Runner.Trio.Local.compose,
      `Runner.Trio.end_layer, `Runner.Trio.pulse_changes, `Runner.Trio.pulse_local,
      `Runner.Directions.adjugate_bound, `Runner.Directions.one_faint, `Runner.Directions.one_short,
      `Runner.Directions.tiny_count, `Runner.Trio.inverse_area, `Runner.Trio.tail_area,
      `Runner.Trio.centered_mean, `Runner.Trio.central_mass, `Runner.Trio.blur_shift,
      `Runner.Trio.blur_lower, `Runner.Trio.grid_ok, `Runner.Trio.grid_integral,
      `Runner.Trio.grid_identity, `Runner.Trio.Local.grid_diff, `Runner.Trio.Local.grid_error,
      `Runner.Directions.Distinct.sub, `Runner.Directions.cluster_count, `Runner.Directions.initial_count,
      `Runner.Trio.scaled_ortho, `Runner.Trio.kernel_mean, `Runner.Trio.mode_bound] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Trio.mode_int, `Runner.Trio.blur_expansion, `Runner.Trio.envelope_expansion,
      `Runner.Directions.split_scale, `Runner.Directions.dyadic_cost, `Runner.Directions.scales_total,
      `Runner.Directions.row_total, `Runner.Trio.mesh_congr, `Runner.Trio.grid_translate,
      `Runner.Trio.Local.clock_ok, `Runner.Trio.grid_correlate, `Runner.Trio.grid_covariance,
      `Runner.Directions.tiny_tile, `Runner.Directions.count, `Runner.Trio.Cover.blur_ok,
      `Runner.Trio.Cover.exists_bound, `Runner.Trio.Clocked.ok, `Runner.Trio.Clocked.looser,
      `Runner.Trio.Clocked.nn, `Runner.Trio.Clocked.per, `Runner.Trio.Clocked.bound,
      `Runner.Trio.covariance, `Runner.Trio.Local.product, `Runner.Trio.mem_returns,
      `Runner.Trio.count_harmonics, `Runner.Trio.duo_zero, `Runner.Trio.box_zero,
      `Runner.Trio.dir_zero, `Runner.Trio.pairDir_zero, `Runner.Trio.full_ne,
      `Runner.Trio.rows_iff, `Runner.Graphs.Run.inj_term, `Runner.Graphs.Run.small_terms,
      `Runner.Graphs.Run.big_terms, `Runner.Graphs.Run.count_all, `Runner.Trio.World.wpos,
      `Runner.Trio.World.hit_eq, `Runner.Trio.World.view_eq, `Runner.Trio.World.near_iff,
      `Runner.Trio.World.self_near, `Runner.Trio.World.apart_symm, `Runner.Trio.World.separate,
      `Runner.Trio.World.distant_iff, `Runner.Trio.World.distant_apart, `Runner.Trio.World.between_iff,
      `Runner.bit_mono, `Runner.bit_inj, `Runner.bit_or_le,
      `Runner.bit_sum_of_hit, `Runner.bit_biUnion, `Runner.Trio.World.view_ok,
      `Runner.Trio.World.view_per, `Runner.Trio.World.view_mass, `Runner.Trio.World.lit_le,
      `Runner.Trio.World.mark_mass_le, `Runner.Trio.World.kept_le, `Runner.Trio.World.marked_total,
      `Runner.Trio.band_nat, `Runner.Trio.alphabet_iff, `Runner.Trio.band_card,
      `Runner.Trio.alphabet_card, `Runner.Trio.signed_slot, `Runner.Trio.multiple_card,
      `Runner.Trio.two_value, `Runner.Trio.two_div, `Runner.Graphs.run_budget,
      `Runner.Graphs.graph_sparse, `Runner.Trio.World.hit_congr, `Runner.Trio.World.awake_congr,
      `Runner.Trio.World.elect_congr, `Runner.Trio.World.tag_congr, `Runner.Trio.World.keep_congr] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Trio.World.mark_congr, `Runner.Trio.World.mark_listens, `Runner.Trio.World.kept_listens,
      `Runner.Trio.World.kept_ok, `Runner.Trio.World.marked_ok, `Runner.Trio.World.marked_per,
      `Runner.Trio.two_iff, `Runner.Trio.right_projection, `Runner.Trio.right_nonzero,
      `Runner.Trio.right_count, `Runner.Trio.flip_rows, `Runner.Trio.pair_count,
      `Runner.Trio.box_iff, `Runner.Trio.rows_mono, `Runner.Trio.flatten_rows,
      `Runner.Trio.all_count, `Runner.Trio.World.scaled_local, `Runner.Trio.World.clear_near,
      `Runner.Trio.World.mark_clocked, `Runner.Trio.World.lit_scaled, `Runner.Trio.World.lit_clocked,
      `Runner.Trio.World.lit_ok, `Runner.Trio.World.conflict_clocked, `Runner.Trio.World.lit_mass,
      `Runner.Trio.World.mark_mass, `Runner.Trio.at₃_ext, `Runner.Trio.at₃_zero,
      `Runner.Trio.at₃_sub, `Runner.Trio.mem_project, `Runner.Trio.project_pos,
      `Runner.Trio.coord_top, `Runner.Trio.top_attained, `Runner.Trio.top_le,
      `Runner.Trio.at_abs, `Runner.Trio.at_mul, `Runner.Trio.at_scale,
      `Runner.Trio.at_row, `Runner.Trio.coord_length, `Runner.Trio.length_attained,
      `Runner.Trio.length_le, `Runner.Trio.length_box, `Runner.Trio.full_iff,
      `Runner.Trio.World.close_views, `Runner.Trio.World.close_active, `Runner.Trio.World.pairs_read,
      `Runner.Trio.World.pairs_nn, `Runner.Trio.World.orient, `Runner.Trio.World.oriented_cost,
      `Runner.Trio.World.collision_bound, `Runner.Trio.gcd₃_dvd, `Runner.Trio.dvd_gcd₃,
      `Runner.Trio.gcd₃_scale, `Runner.Trio.top₃_scale, `Runner.Trio.abs₃_mul,
      `Runner.Trio.abs₃_row, `Runner.Trio.mul₃_content, `Runner.Trio.mul₃_length,
      `Runner.Trio.content_pos, `Runner.Trio.length_pos, `Runner.Trio.content_dvd,
      `Runner.Trio.reduce_row, `Runner.Trio.at_lowered, `Runner.Trio.scale_lowered,
      `Runner.Trio.Positive.gcd, `Runner.Trio.Positive.lower, `Runner.Trio.Positive.reduce,
      `Runner.Trio.Positive.span, `Runner.Trio.Plot.ordered, `Runner.Trio.Plot.oriented_eq,
      `Runner.Trio.Plot.oriented_bound, `Runner.Trio.Plot.key_range, `Runner.Trio.Plot.recover] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Trio.cross_zero, `Runner.Trio.cross_sub, `Runner.Trio.dot_mul,
      `Runner.Trio.dot_sub, `Runner.Trio.cross_dir, `Runner.Trio.Parallel.swap,
      `Runner.Trio.Parallel.scale, `Runner.Trio.Parallel.divisible, `Runner.Trio.Parallel.multiple,
      `Runner.Trio.cross_multiple, `Runner.Trio.World.common_near, `Runner.Trio.World.near_swap,
      `Runner.Trio.World.between_of_elected, `Runner.Trio.World.blocker, `Runner.Trio.World.spaced,
      `Runner.Trio.World.conflicts_nn, `Runner.Trio.World.charge_pair, `Runner.Trio.World.dropped,
      `Runner.Trio.World.low, `Runner.Trio.World.touching, `Runner.Trio.World.represents,
      `Runner.Trio.World.disjoint_neighborhoods, `Runner.Trio.Plot.key_block, `Runner.Trio.Plot.far_inj,
      `Runner.Trio.World.names_read, `Runner.Trio.World.pop_read, `Runner.Trio.World.pop_le,
      `Runner.Trio.World.means_le, `Runner.Trio.World.means_nn, `Runner.Trio.World.raw_nn,
      `Runner.Trio.World.pop_integral, `Runner.Trio.World.seen, `Runner.Trio.World.seen_kept,
      `Runner.Trio.World.pop_eq, `Runner.Trio.World.pop_le_hits, `Runner.Trio.World.names_le,
      `Runner.Trio.World.raw_bound, `Runner.Trio.cross_cap, `Runner.Trio.annular_cap,
      `Runner.Trio.Parallel.pivot, `Runner.Trio.slotIndex_bound, `Runner.Trio.slotIndex_diff,
      `Runner.Trio.mem_allOn, `Runner.Trio.mem_listed, `Runner.Trio.listed_sub,
      `Runner.Trio.slot_identifies, `Runner.Trio.lattice_scalars, `Runner.Trio.Positive.span_pos,
      `Runner.Trio.lattice_count, `Runner.Trio.transverse, `Runner.Trio.World.unhit,
      `Runner.Trio.World.empty_ok, `Runner.Trio.World.empty_le, `Runner.Trio.World.empty_read,
      `Runner.Trio.World.empty_bound, `Runner.Trio.World.side_union, `Runner.Trio.World.small_union,
      `Runner.Trio.World.tag_unique, `Runner.Trio.World.kept_spec, `Runner.Trio.World.kept_value,
      `Runner.Trio.World.erase_color, `Runner.Trio.World.count₂, `Runner.Trio.World.count₃,
      `Runner.Trio.Plot.Link.line, `Runner.Trio.Plot.Link.distinct, `Runner.Trio.Plot.near_inj,
      `Runner.Trio.World.view_lag, `Runner.Trio.World.raw_variation, `Runner.Trio.World.marked_cont,
      `Runner.Trio.World.raw_cont, `Runner.Trio.World.singles_cont, `Runner.Trio.World.singles_zero] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Trio.World.balanced, `Runner.Trio.read_pair, `Runner.Trio.read_triple,
      `Runner.Trio.World.second_read, `Runner.Trio.World.third_read, `Runner.Trio.World.observed,
      `Runner.Trio.Plot.far_count, `Runner.Trio.Plot.near_count, `Runner.Trio.Plot.packing,
      `Runner.Trio.Parallel.trans, `Runner.Trio.Parallel.factor, `Runner.Trio.mul_full,
      `Runner.Trio.pure_of_line, `Runner.Trio.Pure.count, `Runner.Trio.row_count_cases,
      `Runner.Trio.World.rate_pos, `Runner.Trio.World.spread_pos, `Runner.Trio.World.cost_pos,
      `Runner.Trio.World.budget_cost, `Runner.Trio.World.spread_cost, `Runner.Trio.World.fringe_cost,
      `Runner.Trio.World.loss_cost, `Runner.Trio.Cover.double_series, `Runner.Trio.Cover.triple_series,
      `Runner.Trio.Cover.double_bound, `Runner.Trio.Cover.triple_bound, `Runner.Trio.Plot.packing_price,
      `Runner.Trio.Plot.alphabet_price, `Runner.Trio.World.dual_read, `Runner.Trio.World.joint_cost,
      `Runner.Trio.World.both_bound, `Runner.Trio.World.dual_small, `Runner.Trio.World.sparse_both,
      `Runner.Trio.World.select_or_done, `Runner.Trio.World.far_flip, `Runner.Trio.World.split_size,
      `Runner.Trio.World.mark_scaled, `Runner.Trio.World.mark_correlate, `Runner.Trio.World.far_estimate,
      `Runner.Trio.World.far_row, `Runner.Trio.World.far_lower, `Runner.Trio.World.conflict_mass,
      `Runner.Trio.World.inverse_gcd, `Runner.Trio.World.blocked_pair, `Runner.Trio.World.distant_size,
      `Runner.Trio.World.blocked_row, `Runner.Trio.World.total_loss, `Runner.Trio.extra_pos,
      `Runner.Trio.retained_pos, `Runner.Trio.World.radius_pos, `Runner.Trio.World.radius_le,
      `Runner.Trio.World.retained_le, `Runner.Trio.World.radius_size, `Runner.Trio.World.cap_nn,
      `Runner.Trio.World.cap_bound, `Runner.Trio.World.cap_allowance, `Runner.Trio.World.cap_total,
      `Runner.Trio.World.cap_total_bound, `Runner.Trio.World.miss_nn, `Runner.Trio.World.miss_ok,
      `Runner.Trio.World.miss_le, `Runner.Trio.World.miss_pair, `Runner.Trio.World.lost_total,
      `Runner.Trio.World.D_nn, `Runner.Trio.World.envelope, `Runner.Trio.World.envelopes,
      `Runner.Trio.World.Dominates.kept, `Runner.Trio.World.Dominates.coeff, `Runner.Trio.World.kept_per,
      `Runner.Trio.World.kept_clock₂, `Runner.Trio.World.kept_clock₃, `Runner.Trio.cost₃_nn] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Trio.World.fee_nn, `Runner.Trio.World.tripleFee_nn, `Runner.Trio.World.Dominates.pair_le,
      `Runner.Trio.World.Dominates.triple_le, `Runner.Trio.World.pay_endpoints, `Runner.Trio.World.Y_le,
      `Runner.Trio.World.bonus_control, `Runner.Trio.World.not_together, `Runner.Trio.World.Dominates.fee₂,
      `Runner.Trio.World.Dominates.fee₃, `Runner.Trio.order_div, `Runner.Trio.common_order,
      `Runner.Trio.Positive.common, `Runner.Trio.Positive.least, `Runner.Trio.Positive.le_order,
      `Runner.Trio.Positive.red_le, `Runner.Trio.Positive.high_le, `Runner.Trio.at_compressed,
      `Runner.Trio.compressed_pos, `Runner.Trio.compressed_inj, `Runner.Trio.code_divides,
      `Runner.Trio.compressed_height, `Runner.Trio.World.duet_unit, `Runner.Trio.World.duet_bound,
      `Runner.Trio.World.chorus_eq, `Runner.Trio.World.chorus_bound, `Runner.Trio.World.paid₂,
      `Runner.Trio.World.paid₃, `Runner.Trio.short_iff, `Runner.Trio.section_iff,
      `Runner.Trio.project_card, `Runner.Trio.plainBox_card, `Runner.Trio.section_box,
      `Runner.Trio.section_inj, `Runner.Trio.section_crude, `Runner.Trio.encoded_pos,
      `Runner.Trio.section_bound, `Runner.Trio.count_four, `Runner.Trio.grid_count,
      `Runner.Trio.section_grid, `Runner.Trio.fiber_count, `Runner.Trio.World.Dominates.pay₂,
      `Runner.Trio.World.Dominates.pay₃, `Runner.Trio.World.added₂, `Runner.Trio.World.added₃,
      `Runner.Trio.World.Dominates.upper₂, `Runner.Trio.World.Dominates.upper₃, `Runner.Trio.tangent_bits,
      `Runner.Trio.log_linear, `Runner.Trio.floor_log, `Runner.Trio.height_unit,
      `Runner.Trio.count_three, `Runner.Trio.count_four_bp, `Runner.Trio.World.transfer,
      `Runner.Trio.transfer_three, `Runner.Trio.transfer_four, `Runner.Trio.account_nn,
      `Runner.Trio.charged, `Runner.Trio.charge_total, `Runner.Trio.dyadic_span,
      `Runner.Trio.pay_lattice, `Runner.Trio.heights₃, `Runner.Trio.heights₄,
      `Runner.Trio.lattice_total, `Runner.Trio.pos_iff, `Runner.Trio.Pure.pay,
      `Runner.Trio.Pure.account, `Runner.Trio.triple_budget, `Runner.Trio.small_total,
      `Runner.Trio.large_total, `Runner.Trio.relations_product, `Runner.Trio.few_relations] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Trio.nonzero_mem, `Runner.Trio.nonzero_card, `Runner.Trio.initial_union,
      `Runner.Trio.FixedBound.position, `Runner.Trio.FixedBound.small, `Runner.Trio.HeightBound.position,
      `Runner.Trio.HeightBound.small, `Runner.Trio.since_big, `Runner.Trio.count_transfer₃,
      `Runner.Trio.count_transfer₄, `Runner.Trio.second_mem, `Runner.Trio.first_mem,
      `Runner.Trio.fixed_edge_inj, `Runner.Trio.fixed_edges, `Runner.Sectors.Level.active,
      `Runner.Sectors.Level.large, `Runner.Sectors.Level.envelope, `Runner.Sectors.limit,
      `Runner.Trio.volume₃_pos, `Runner.Trio.permuted, `Runner.Trio.Adds.orient,
      `Runner.Trio.Adds.reduce, `Runner.Trio.abs_add, `Runner.Sectors.base_prim,
      `Runner.Sectors.center_scaled, `Runner.Sectors.prim_div, `Runner.Sectors.prim_center,
      `Runner.Trio.cubicIndex_range, `Runner.Trio.cubic_output, `Runner.Trio.Adds.valuation,
      `Runner.Trio.defect_one, `Runner.Sectors.symbol_mem, `Runner.Sectors.symbol_inj,
      `Runner.Sectors.small_card, `Runner.Sectors.tiny_price, `Runner.Sectors.witness_exists,
      `Runner.Trio.coeff_coord, `Runner.Trio.coeff_pos, `Runner.Trio.volume₃_ord,
      `Runner.Trio.least_zero, `Runner.Trio.defect_all, `Runner.power_compare,
      `Runner.tower_compare, `Runner.cubic_ceiling, `Runner.threshold_pos,
      `Runner.power_bits, `Runner.tower_bits, `Runner.cubic_bits,
      `Runner.quartic_bits, `Runner.many_cubic, `Runner.Trio.overflow_le,
      `Runner.Trio.speed_height, `Runner.Trio.omit_one, `Runner.Sectors.unique_ratio,
      `Runner.Sectors.Witness.scale_cap, `Runner.Sectors.Witness.center_pos, `Runner.Sectors.Witness.ratio,
      `Runner.Sectors.Witness.reduce, `Runner.Sectors.Witness.parts, `Runner.Sectors.fund,
      `Runner.Sectors.short_product, `Runner.Sectors.direct_fund, `Runner.Trio.term_height,
      `Runner.Trio.cap_height, `Runner.Trio.quartic_top, `Runner.Sectors.thick_numerator,
      `Runner.Sectors.direct_ratio, `Runner.Sectors.direct_count, `Runner.Trio.Wide.reduce,
      `Runner.Trio.weighted_shape, `Runner.Trio.quartic_explicit, `Runner.Trio.quartic_arithmetic] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Sectors.repair_large, `Runner.Sectors.dyadic_size, `Runner.Sectors.dyadic_large,
      `Runner.Sectors.product_scale, `Runner.Sectors.repair_fund, `Runner.Sectors.signed_quotient,
      `Runner.Sectors.repaired_row, `Runner.Sectors.big_offer, `Runner.Sectors.feasible_count,
      `Runner.Sectors.price_at, `Runner.Sectors.combine_box, `Runner.Sectors.combined_fee,
      `Runner.Sectors.slope_step, `Runner.Sectors.cubic_slope, `Runner.Sectors.quartic_slope,
      `Runner.Sectors.budget_wide, `Runner.Sectors.fee_le, `Runner.Sectors.high_count,
      `Runner.Sectors.coordinates, `Runner.Sectors.single_pair, `Runner.Sectors.oriented_count,
      `Runner.Sectors.cycle_three, `Runner.Sectors.cycle_inj, `Runner.Sectors.cycle_project,
      `Runner.Sectors.cycle_list, `Runner.Sectors.cycle_prim, `Runner.Sectors.certify,
      `Runner.Sectors.one_large, `Runner.Sectors.rotate_count, `Runner.Sectors.detected_count,
      `Runner.Sectors.small_fee, `Runner.Sectors.position_count, `Runner.Sectors.large_three,
      `Runner.Sectors.large_four, `Runner.cubic_survival, `Runner.quartic_survival,
      `Runner.cubes, `Runner.higher_powers, `Runner.high_of_survival,
      `Runner.tower_pos, `Runner.cubic_pos, `Runner.quartic_pos,
      `Runner.cubic_high, `Runner.quartic_high, `Runner.cubes_high,
      `Runner.powers_high, `Runner.Article.dist_wrap, `Runner.Article.proportion_eq,
      `Runner.Article.peak_eq, `Runner.Article.separated_iff, `Runner.Article.count_eq,
      `Runner.Article.sparse_iff, `Runner.Article.phases_iff, `Runner.Article.one,
      `Runner.Article.one_gap, `Runner.Article.two, `Runner.Article.shift13,
      `Runner.Article.high_iff, `Runner.Article.tower_bound, `Runner.Article.three,
      `Runner.Article.four, `Runner.Article.growing_width, `Runner.Article.Sources.height,
      `Runner.Article.Sources.x_cover] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Runner.Article.one, `Runner.Article.one_gap, `Runner.Article.two,
      `Runner.Article.growing_width, `Runner.sparse_survival, `Runner.square_speeds,
      `Runner.uniform_survival, `Runner.uniform_gap] do
    scope decls verified key false false
  for key in [`Runner.Article.three, `Runner.cubic_survival, `Runner.cubes] do
    scope decls verified key true false
  for key in [`Runner.Article.four, `Runner.quartic_survival, `Runner.higher_powers] do
    scope decls verified key true true
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
