import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game0_5
theorem node0 : Win 0 5 [14, 49, 56, 133, 134] := by
  apply moveCols [14, 56, 49, 133, 134] (by decide)
  apply rectangle [1] [4, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [49, 42, 28, 134, 133] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [49, 44, 26, 134, 133] (by decide) (endgame 0 0 (by decide))
theorem node1 : Win 0 5 [14, 41, 49, 134, 148] := by
  apply moveCols [41, 148, 14, 49, 134] (by decide)
  apply rectangle [0, 3] [2, 4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [49, 44, 14, 134, 145] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [14, 49, 56, 133, 134] (by decide) node0
  · exact moveCols [37, 49, 14, 134, 152] (by decide) (endgame 2 4 (by decide))
  · exact moveCols [49, 49, 14, 134, 140] (by decide) (endgame 4 2 (by decide))
theorem node2 : Win 0 5 [14, 22, 41, 148, 161] := by
  apply moveCols [14, 161, 22, 41, 148] (by decide)
  apply rectangle [1, 3] [5, 7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 44, 22, 131, 148] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [35, 41, 140, 22, 148] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [41, 38, 22, 137, 148] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 41, 134, 22, 148] (by decide) (endgame 3 2 (by decide))
theorem node3 : Win 0 5 [14, 37, 41, 146, 148] := by
  apply moveCols [37, 146, 14, 41, 148] (by decide)
  apply rectangle [2] [1, 4, 7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [35, 41, 148, 14, 148] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [14, 41, 49, 134, 148] (by decide) node1
  · exact moveCols [14, 22, 41, 148, 161] (by decide) node2
theorem start : Win 0 5 (initial 0 5) := by
  exact moveCols [14, 37, 41, 146, 148] (by decide) node3
#print axioms start
end Ribbon.Game0_5
