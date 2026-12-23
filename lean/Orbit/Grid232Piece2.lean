import Orbit.Slices

noncomputable section
namespace Runner

set_option maxHeartbeats 1600000 in
lemma row232_8 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 8) (checkpoint (8+1)) (141927/200000) (3509/1000000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row232_9 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 9) (checkpoint (9+1)) (34697/50000) (3323/1000000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row232_10 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 10) (checkpoint (10+1)) (679011/1000000) (1563/500000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row232_11 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 11) (checkpoint (11+1)) (332373/500000) (583/200000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

end Runner
