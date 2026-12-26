import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game3_5
theorem node0 : Win 3 5 [22, 26, 28, 37, 41] := by
  apply moveCols [22, 41, 26, 28, 37] (by decide)
  apply rectangle [1] [0, 3, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [42, 37, 26, 21, 28] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [35, 37, 28, 26, 28] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 52, 11, 28, 26] (by decide) (endgame 0 0 (by decide))
theorem start : Win 3 5 (initial 3 5) := by
  exact moveCols [22, 26, 28, 37, 41] (by decide) node0
#print axioms start
end Ribbon.Game3_5
