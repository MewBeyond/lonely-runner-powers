import Orbit.Slices

noncomputable section
namespace Runner

set_option maxHeartbeats 1600000 in
lemma row30_12 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 12) (checkpoint (12+1)) (832269/1000000) (2687/1000000) (45233/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row30_13 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 13) (checkpoint (13+1)) (825941/1000000) (2439/1000000) (45607/200000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row30_14 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 14) (checkpoint (14+1)) (409917/500000) (1081/500000) (22979/100000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

set_option maxHeartbeats 1600000 in
lemma row30_15 :
    RowOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000)
      (checkpoint 15) (checkpoint (15+1)) (101741/125000) (461/250000) (231443/1000000) := by
  norm_num [RowOK, widthJ, checkpoint, fog, sizeLimit, overhead, delta,
    cutFactor, chargeBound, max_def]

end Runner
