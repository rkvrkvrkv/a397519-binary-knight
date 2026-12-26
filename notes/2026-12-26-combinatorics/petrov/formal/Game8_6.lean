import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game8_6
theorem node0 : Win 8 6 [14, 37, 73, 138] := by
  apply moveCols [37, 73, 14, 138] (by decide)
  apply rectangle [2] [3, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 69, 14, 138] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [97, 13, 14, 138] (by decide) (endgame 3 2 (by decide))
theorem start : Win 8 6 (initial 8 6) := by
  exact moveCols [14, 37, 73, 138] (by decide) node0
#print axioms start
end Ribbon.Game8_6
