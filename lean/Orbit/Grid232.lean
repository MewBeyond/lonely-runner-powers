import Orbit.Grid232Piece0
import Orbit.Grid232Piece1
import Orbit.Grid232Piece2
import Orbit.Grid232Piece3

noncomputable section
namespace Runner

lemma gauge232 :
    Gauge (1/25) (9/1000) (13/1000) (500000/499493) (509000000/484008717) (439649147/3185831000) := by
  constructor <;> norm_num

lemma panel232 : PanelOK 232 (1/25) (9/1000) (13/1000) (509000000/484008717) (439649147/3185831000) := by
  apply from_rows
  intro i hi
  interval_cases i
  · exact ⟨_,_,_,row232_0⟩
  · exact ⟨_,_,_,row232_1⟩
  · exact ⟨_,_,_,row232_2⟩
  · exact ⟨_,_,_,row232_3⟩
  · exact ⟨_,_,_,row232_4⟩
  · exact ⟨_,_,_,row232_5⟩
  · exact ⟨_,_,_,row232_6⟩
  · exact ⟨_,_,_,row232_7⟩
  · exact ⟨_,_,_,row232_8⟩
  · exact ⟨_,_,_,row232_9⟩
  · exact ⟨_,_,_,row232_10⟩
  · exact ⟨_,_,_,row232_11⟩
  · exact ⟨_,_,_,row232_12⟩
  · exact ⟨_,_,_,row232_13⟩
  · exact ⟨_,_,_,row232_14⟩
  · exact ⟨_,_,_,row232_15⟩

end Runner
