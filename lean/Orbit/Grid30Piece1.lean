import Orbit.Slices

noncomputable section
namespace Runner

set_option maxHeartbeats 1600000 in
lemma row30_4 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 4) (checkpoint (4+1)) (895937/1000000) (4173/1000000) (25423/125000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row30_5 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 5) (checkpoint (5+1)) (886017/1000000) (4017/1000000) (103773/500000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row30_6 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 6) (checkpoint (6+1)) (876893/1000000) (771/200000) (52783/250000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row30_7 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 7) (checkpoint (7+1)) (868401/1000000) (1843/500000) (13393/62500) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

end Runner
