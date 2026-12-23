import Orbit.Slices

noncomputable section
namespace Runner

set_option maxHeartbeats 1600000 in
lemma row30_0 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 0) (checkpoint (0+1)) (476671/500000) (593/125000) (1063/6250) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row30_1 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 1) (checkpoint (1+1)) (934121/1000000) (72/15625) (183697/1000000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row30_2 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 2) (checkpoint (2+1)) (459679/500000) (4467/1000000) (96081/500000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row30_3 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 3) (checkpoint (3+1)) (226727/250000) (4323/1000000) (198403/1000000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

end Runner
