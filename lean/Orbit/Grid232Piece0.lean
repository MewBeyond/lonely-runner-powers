import Orbit.Slices

noncomputable section
namespace Runner

set_option maxHeartbeats 1600000 in
lemma row232_0 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 0) (checkpoint (0+1)) (902937/1000000) (593/125000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row232_1 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 1) (checkpoint (1+1)) (17259/20000) (72/15625) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row232_2 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 2) (checkpoint (2+1)) (832239/1000000) (4467/1000000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row232_3 :
    RowOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000)
      (checkpoint 3) (checkpoint (3+1)) (806337/1000000) (4323/1000000) (23147/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

end Runner
