import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game1_6
theorem node0 : Win 1 6 [14, 49, 88, 134, 261] := by
  apply moveCols [14, 88, 49, 134, 261] (by decide)
  apply rectangle [1] [4, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [49, 74, 28, 134, 261] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [49, 76, 26, 134, 261] (by decide) (endgame 0 0 (by decide))
theorem node1 : Win 1 6 [14, 49, 69, 134, 280] := by
  apply moveCols [49, 69, 14, 134, 280] (by decide)
  apply rectangle [4] [2, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [37, 81, 14, 134, 280] (by decide) (endgame 2 4 (by decide))
  · exact moveCols [97, 21, 14, 134, 280] (by decide) (endgame 2 4 (by decide))
theorem node2 : Win 1 6 [14, 49, 73, 134, 276] := by
  apply moveCols [73, 276, 14, 49, 134] (by decide)
  apply rectangle [0, 3] [2, 4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [49, 76, 14, 134, 273] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [14, 49, 88, 134, 261] (by decide) node0
  · exact moveCols [14, 49, 69, 134, 280] (by decide) node1
  · exact moveCols [49, 81, 14, 134, 268] (by decide) (endgame 4 2 (by decide))
theorem node3 : Win 1 6 [22, 37, 73, 138, 276] := by
  apply moveCols [22, 73, 37, 138, 276] (by decide)
  apply rectangle [1, 2] [0, 3] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [37, 74, 21, 138, 276] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [37, 67, 28, 138, 276] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 76, 19, 138, 276] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [37, 69, 26, 138, 276] (by decide) (endgame 2 3 (by decide))
theorem node4 : Win 1 6 [22, 44, 73, 131, 276] := by
  apply moveCols [44, 73, 22, 131, 276] (by decide)
  apply rectangle [2] [0, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 76, 22, 131, 276] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [104, 13, 22, 131, 276] (by decide) (endgame 3 2 (by decide))
theorem node5 : Win 1 6 [14, 22, 73, 161, 276] := by
  apply moveCols [14, 161, 22, 73, 276] (by decide)
  apply rectangle [1, 2, 3] [7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [35, 73, 140, 22, 276] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [22, 37, 73, 138, 276] (by decide) node3
  · exact moveCols [41, 73, 134, 22, 276] (by decide) (endgame 3 2 (by decide))
theorem node6 : Win 1 6 [14, 37, 73, 146, 276] := by
  apply moveCols [37, 146, 14, 73, 276] (by decide)
  apply rectangle [2] [1, 4, 7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [35, 73, 148, 14, 276] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [14, 49, 73, 134, 276] (by decide) node2
  · exact moveCols [14, 22, 73, 161, 276] (by decide) node5
theorem start : Win 1 6 (initial 1 6) := by
  exact moveCols [14, 37, 73, 146, 276] (by decide) node6
#print axioms start
end Ribbon.Game1_6
