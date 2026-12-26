import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game2_5
theorem node0 : Win 2 5 [14, 38, 41, 145, 644] := by
  apply moveCols [14, 145, 38, 41, 644] (by decide)
  apply rectangle [2, 3] [4, 7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 38, 26, 133, 644] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [38, 41, 21, 138, 644] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [41, 38, 22, 137, 644] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [38, 41, 25, 134, 644] (by decide) (endgame 2 3 (by decide))
theorem node1 : Win 2 5 [14, 22, 41, 161, 644] := by
  apply moveCols [14, 161, 22, 41, 644] (by decide)
  apply rectangle [1, 3] [5, 7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 44, 22, 131, 644] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [35, 41, 140, 22, 644] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [41, 38, 22, 137, 644] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 41, 134, 22, 644] (by decide) (endgame 3 2 (by decide))
theorem node2 : Win 2 5 [14, 37, 49, 138, 644] := by
  apply moveCols [14, 49, 37, 138, 644] (by decide)
  apply rectangle [1, 2] [4, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [35, 37, 28, 138, 644] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 44, 19, 138, 644] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [37, 37, 26, 138, 644] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 42, 21, 138, 644] (by decide) (endgame 0 0 (by decide))
theorem node3 : Win 2 5 [22, 41, 42, 133, 644] := by
  apply moveCols [42, 133, 22, 41, 644] (by decide)
  apply rectangle [1, 3, 5] [2] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [41, 44, 22, 131, 644] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 38, 22, 137, 644] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [14, 22, 41, 161, 644] (by decide) node1
theorem node4 : Win 2 5 [14, 42, 49, 133, 644] := by
  apply moveCols [14, 49, 42, 133, 644] (by decide)
  apply rectangle [1, 2, 3] [4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [42, 35, 28, 133, 644] (by decide) (endgame 3 1 (by decide))
  · exact moveCols [42, 37, 26, 133, 644] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [22, 41, 42, 133, 644] (by decide) node3
theorem node5 : Win 2 5 [7, 37, 56, 140, 642] := by
  apply moveCols [7, 56, 37, 140, 642] (by decide)
  apply rectangle [1, 2] [3, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [37, 50, 13, 140, 642] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [37, 37, 26, 642, 140] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 52, 11, 140, 642] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [35, 37, 28, 140, 642] (by decide) (endgame 2 3 (by decide))
theorem node6 : Win 2 5 [14, 37, 56, 133, 642] := by
  apply moveCols [14, 133, 37, 56, 642] (by decide)
  apply rectangle [1] [0, 7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [37, 56, 13, 134, 642] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [7, 37, 56, 140, 642] (by decide) node5
theorem node7 : Win 2 5 [14, 44, 49, 133, 642] := by
  apply moveCols [44, 49, 14, 133, 642] (by decide)
  apply rectangle [2] [0, 4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 52, 14, 133, 642] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [14, 37, 56, 133, 642] (by decide) node6
theorem node8 : Win 2 5 [14, 44, 49, 131, 644] := by
  apply moveCols [131, 644, 14, 44, 49] (by decide)
  apply rectangle [0] [2, 9] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [49, 44, 14, 134, 641] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [14, 44, 49, 133, 642] (by decide) node7
theorem node9 : Win 2 5 [14, 41, 49, 134, 644] := by
  apply moveCols [41, 134, 14, 49, 644] (by decide)
  apply rectangle [0, 3] [1, 2] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [14, 42, 49, 133, 644] (by decide) node4
  · exact moveCols [14, 44, 49, 131, 644] (by decide) node8
  · exact moveCols [35, 49, 140, 14, 644] (by decide) (endgame 4 2 (by decide))
  · exact moveCols [14, 37, 49, 138, 644] (by decide) node2
theorem node10 : Win 2 5 [14, 37, 41, 146, 644] := by
  apply moveCols [37, 146, 14, 41, 644] (by decide)
  apply rectangle [2] [1, 4, 7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [35, 41, 148, 14, 644] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [14, 41, 49, 134, 644] (by decide) node9
  · exact moveCols [14, 22, 41, 161, 644] (by decide) node1
theorem start : Win 2 5 (initial 2 5) := by
  exact moveCols [14, 37, 41, 146, 644] (by decide) node10
#print axioms start
end Ribbon.Game2_5
