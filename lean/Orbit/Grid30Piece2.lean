import Orbit.Slices

noncomputable section
namespace Runner

set_option maxHeartbeats 1600000 in
lemma row30_8 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 8) (checkpoint (8+1)) (107553/125000) (3509/1000000) (21711/100000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row30_9 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 9) (checkpoint (9+1)) (10661/12500) (3323/1000000) (219667/1000000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row30_10 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 10) (checkpoint (10+1)) (845703/1000000) (1563/500000) (111003/500000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row30_11 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 11) (checkpoint (11+1)) (419423/500000) (583/200000) (112081/500000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

end Runner
