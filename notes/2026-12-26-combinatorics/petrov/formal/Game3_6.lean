import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game3_6
theorem node0 : Win 3 6 [22, 26, 28, 37, 73] := by
  apply moveCols [22, 73, 26, 28, 37] (by decide)
  apply rectangle [1] [0, 3, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [37, 74, 21, 26, 28] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [37, 67, 28, 26, 28] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 84, 11, 28, 26] (by decide) (endgame 0 0 (by decide))
theorem start : Win 3 6 (initial 3 6) := by
  exact moveCols [22, 26, 28, 37, 73] (by decide) node0
#print axioms start
end Ribbon.Game3_6
