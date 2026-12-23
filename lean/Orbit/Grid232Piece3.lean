import Orbit.Slices

noncomputable section
namespace Runner

set_option maxHeartbeats 1600000 in
lemma row232_12 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 12) (checkpoint (12+1)) (651063/1000000) (2687/1000000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row232_13 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 13) (checkpoint (13+1)) (318949/500000) (2439/1000000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row232_14 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 14) (checkpoint (14+1)) (312597/500000) (1081/500000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row232_15 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 15) (checkpoint (15+1)) (153227/250000) (461/250000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

end Runner
