import Orbit.Slices

noncomputable section
namespace Runner

set_option maxHeartbeats 1600000 in
lemma row232_4 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 4) (checkpoint (4+1)) (783513/1000000) (4173/1000000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row232_5 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 5) (checkpoint (5+1)) (190719/250000) (4017/1000000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row232_6 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 6) (checkpoint (6+1)) (92987/125000) (771/200000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row232_7 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 7) (checkpoint (7+1)) (726229/1000000) (1843/500000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

end Runner
