import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game2_6
theorem node0 : Win 2 6 [22, 38, 73, 137, 644] := by
  apply moveCols [38, 73, 22, 137, 644] (by decide)
  apply rectangle [5] [0, 3, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [104, 7, 22, 137, 644] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [97, 14, 22, 137, 644] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [41, 70, 22, 137, 644] (by decide) (endgame 0 0 (by decide))
theorem node1 : Win 2 6 [26, 38, 73, 133, 644] := by
  apply moveCols [38, 73, 26, 133, 644] (by decide)
  apply rectangle [5] [0, 3, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [104, 7, 26, 133, 644] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [97, 14, 26, 133, 644] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [41, 70, 26, 133, 644] (by decide) (endgame 0 0 (by decide))
theorem node2 : Win 2 6 [14, 38, 73, 145, 644] := by
  apply moveCols [14, 145, 38, 73, 644] (by decide)
  apply rectangle [2, 3] [4, 7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [26, 38, 73, 133, 644] (by decide) node1
  · exact moveCols [38, 73, 21, 138, 644] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [22, 38, 73, 137, 644] (by decide) node0
  · exact moveCols [38, 73, 25, 134, 644] (by decide) (endgame 2 3 (by decide))
theorem node3 : Win 2 6 [22, 37, 73, 138, 644] := by
  apply moveCols [22, 73, 37, 138, 644] (by decide)
  apply rectangle [1, 2] [0, 3] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [37, 74, 21, 138, 644] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [37, 67, 28, 138, 644] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 76, 19, 138, 644] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [37, 69, 26, 138, 644] (by decide) (endgame 2 3 (by decide))
theorem node4 : Win 2 6 [22, 44, 73, 131, 644] := by
  apply moveCols [44, 73, 22, 131, 644] (by decide)
  apply rectangle [2] [0, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 76, 22, 131, 644] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [104, 13, 22, 131, 644] (by decide) (endgame 3 2 (by decide))
theorem node5 : Win 2 6 [14, 22, 73, 161, 644] := by
  apply moveCols [14, 161, 22, 73, 644] (by decide)
  apply rectangle [1, 2, 3] [7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [35, 73, 140, 22, 644] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [22, 37, 73, 138, 644] (by decide) node3
  · exact moveCols [41, 73, 134, 22, 644] (by decide) (endgame 3 2 (by decide))
theorem node6 : Win 2 6 [26, 37, 74, 133, 644] := by
  apply moveCols [37, 74, 26, 133, 644] (by decide)
  apply rectangle [5] [1, 3, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [104, 7, 26, 133, 644] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [98, 13, 26, 133, 644] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [42, 69, 26, 133, 644] (by decide) (endgame 3 2 (by decide))
theorem node7 : Win 2 6 [22, 41, 74, 133, 644] := by
  apply moveCols [74, 133, 22, 41, 644] (by decide)
  apply rectangle [1, 3] [0, 2] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 73, 134, 22, 644] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [41, 76, 22, 131, 644] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 67, 140, 22, 644] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [41, 70, 22, 137, 644] (by decide) (endgame 0 0 (by decide))
theorem node8 : Win 2 6 [28, 35, 74, 133, 644] := by
  apply moveCols [35, 74, 28, 133, 644] (by decide)
  apply rectangle [0] [3, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [42, 67, 28, 133, 644] (by decide) (endgame 3 1 (by decide))
  · exact moveCols [98, 11, 28, 133, 644] (by decide) (endgame 3 2 (by decide))
theorem node9 : Win 2 6 [14, 49, 74, 133, 644] := by
  apply moveCols [14, 49, 74, 133, 644] (by decide)
  apply rectangle [1, 2, 3] [4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [28, 35, 74, 133, 644] (by decide) node8
  · exact moveCols [26, 37, 74, 133, 644] (by decide) node6
  · exact moveCols [22, 41, 74, 133, 644] (by decide) node7
theorem node10 : Win 2 6 [7, 37, 88, 140, 642] := by
  apply moveCols [7, 88, 37, 140, 642] (by decide)
  apply rectangle [1, 2] [3, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [37, 82, 13, 140, 642] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [37, 69, 26, 642, 140] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 84, 11, 140, 642] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [37, 67, 28, 140, 642] (by decide) (endgame 2 3 (by decide))
theorem node11 : Win 2 6 [14, 37, 88, 133, 642] := by
  apply moveCols [14, 133, 37, 88, 642] (by decide)
  apply rectangle [1] [0, 7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [37, 88, 13, 134, 642] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [7, 37, 88, 140, 642] (by decide) node10
theorem node12 : Win 2 6 [14, 49, 76, 133, 642] := by
  apply moveCols [49, 76, 14, 133, 642] (by decide)
  apply rectangle [4] [2, 3, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [14, 37, 88, 133, 642] (by decide) node11
  · exact moveCols [41, 84, 14, 133, 642] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [97, 28, 14, 133, 642] (by decide) (endgame 2 3 (by decide))
theorem node13 : Win 2 6 [14, 49, 76, 131, 644] := by
  apply moveCols [131, 644, 14, 49, 76] (by decide)
  apply rectangle [0] [2, 9] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [49, 76, 14, 134, 641] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [14, 49, 76, 133, 642] (by decide) node12
theorem node14 : Win 2 6 [21, 42, 69, 138, 644] := by
  apply moveCols [42, 69, 21, 138, 644] (by decide)
  apply rectangle [5] [0, 2, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [100, 11, 21, 138, 644] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [97, 14, 21, 138, 644] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 74, 21, 138, 644] (by decide) (endgame 0 0 (by decide))
theorem node15 : Win 2 6 [19, 44, 69, 138, 644] := by
  apply moveCols [44, 69, 19, 138, 644] (by decide)
  apply rectangle [3] [0, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [37, 76, 19, 138, 644] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [100, 13, 19, 138, 644] (by decide) (endgame 2 3 (by decide))
theorem node16 : Win 2 6 [14, 49, 69, 138, 644] := by
  apply moveCols [14, 49, 69, 138, 644] (by decide)
  apply rectangle [1, 2] [4, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [35, 69, 28, 138, 644] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [19, 44, 69, 138, 644] (by decide) node15
  · exact moveCols [37, 69, 26, 138, 644] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [21, 42, 69, 138, 644] (by decide) node14
theorem node17 : Win 2 6 [14, 49, 73, 134, 644] := by
  apply moveCols [73, 134, 14, 49, 644] (by decide)
  apply rectangle [0, 3] [1, 2] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [14, 49, 74, 133, 644] (by decide) node9
  · exact moveCols [14, 49, 76, 131, 644] (by decide) node13
  · exact moveCols [49, 67, 140, 14, 644] (by decide) (endgame 4 2 (by decide))
  · exact moveCols [14, 49, 69, 138, 644] (by decide) node16
theorem node18 : Win 2 6 [14, 37, 73, 146, 644] := by
  apply moveCols [37, 146, 14, 73, 644] (by decide)
  apply rectangle [2] [1, 4, 7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [35, 73, 148, 14, 644] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [14, 49, 73, 134, 644] (by decide) node17
  · exact moveCols [14, 22, 73, 161, 644] (by decide) node5
theorem start : Win 2 6 (initial 2 6) := by
  exact moveCols [14, 37, 73, 146, 644] (by decide) node18
#print axioms start
end Ribbon.Game2_6
