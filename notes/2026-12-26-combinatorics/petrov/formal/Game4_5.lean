import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game4_5
theorem node0 : Win 4 5 [22, 26, 37, 41, 140] := by
  apply moveCols [22, 41, 26, 37, 140] (by decide)
  apply rectangle [1, 2] [0, 3] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [42, 37, 26, 21, 140] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [35, 37, 28, 26, 140] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 44, 19, 26, 140] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [37, 37, 26, 26, 140] (by decide) (endgame 2 3 (by decide))
theorem start : Win 4 5 (initial 4 5) := by
  exact moveCols [22, 26, 37, 41, 140] (by decide) node0
#print axioms start
end Ribbon.Game4_5
