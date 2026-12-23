import Orbit.Grid30Piece0
import Orbit.Grid30Piece1
import Orbit.Grid30Piece2
import Orbit.Grid30Piece3

noncomputable section
namespace Runner

lemma gauge30 :
    Gauge (4/125) (3/200) (17/1000) (500000/499133) (515000000/490647739) (4049867921/32249300000) := by
  constructor <;> norm_num

lemma panel30 : PanelOK 30 (4/125) (3/200) (17/1000) (515000000/490647739) (4049867921/32249300000) := by
  apply from_rows
  intro i hi
  interval_cases i
  · exact ⟨_,_,_,row30_0⟩
  · exact ⟨_,_,_,row30_1⟩
  · exact ⟨_,_,_,row30_2⟩
  · exact ⟨_,_,_,row30_3⟩
  · exact ⟨_,_,_,row30_4⟩
  · exact ⟨_,_,_,row30_5⟩
  · exact ⟨_,_,_,row30_6⟩
  · exact ⟨_,_,_,row30_7⟩
  · exact ⟨_,_,_,row30_8⟩
  · exact ⟨_,_,_,row30_9⟩
  · exact ⟨_,_,_,row30_10⟩
  · exact ⟨_,_,_,row30_11⟩
  · exact ⟨_,_,_,row30_12⟩
  · exact ⟨_,_,_,row30_13⟩
  · exact ⟨_,_,_,row30_14⟩
  · exact ⟨_,_,_,row30_15⟩

end Runner
