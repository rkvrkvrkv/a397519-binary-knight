import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game6_6
theorem node0 : Win 6 6 [21, 37, 74, 138, 392] := by
  apply moveCols [37, 74, 21, 138, 392] (by decide)
  apply rectangle [5] [1, 3, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [104, 7, 21, 138, 392] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [98, 13, 21, 138, 392] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [42, 69, 138, 21, 392] (by decide) (endgame 3 2 (by decide))
theorem node1 : Win 6 6 [14, 41, 81, 134, 392] := by
  apply moveCols [14, 81, 41, 134, 392] (by decide)
  apply rectangle [1, 3] [4, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 67, 28, 134, 392] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [41, 76, 134, 19, 392] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 73, 22, 134, 392] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [41, 70, 134, 25, 392] (by decide) (endgame 0 0 (by decide))
theorem node2 : Win 6 6 [26, 37, 70, 137, 392] := by
  apply moveCols [70, 137, 26, 37, 392] (by decide)
  apply rectangle [1, 2] [0, 3] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [37, 69, 138, 26, 392] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 76, 131, 26, 392] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [37, 67, 140, 26, 392] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 74, 133, 26, 392] (by decide) (endgame 0 0 (by decide))
theorem node3 : Win 6 6 [26, 38, 69, 137, 392] := by
  apply moveCols [38, 69, 26, 137, 392] (by decide)
  apply rectangle [1] [0, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [26, 37, 70, 137, 392] (by decide) node2
  · exact moveCols [100, 7, 26, 137, 392] (by decide) (endgame 2 3 (by decide))
theorem node4 : Win 6 6 [14, 38, 81, 137, 392] := by
  apply moveCols [14, 81, 38, 137, 392] (by decide)
  apply rectangle [1, 2, 3] [4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [38, 67, 137, 28, 392] (by decide) (endgame 2 1 (by decide))
  · exact moveCols [26, 38, 69, 137, 392] (by decide) node3
  · exact moveCols [38, 73, 137, 22, 392] (by decide) (endgame 2 3 (by decide))
theorem node5 : Win 6 6 [14, 44, 81, 138, 385] := by
  apply moveCols [44, 81, 14, 138, 385] (by decide)
  apply rectangle [5] [0, 4, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [112, 13, 14, 138, 385] (by decide) (endgame 4 3 (by decide))
  · exact moveCols [97, 28, 14, 138, 385] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [49, 76, 138, 14, 385] (by decide) (endgame 0 0 (by decide))
theorem node6 : Win 6 6 [11, 41, 84, 140, 386] := by
  apply moveCols [11, 84, 41, 140, 386] (by decide)
  apply rectangle [1, 3] [2, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 82, 140, 13, 386] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 73, 22, 386, 140] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [41, 88, 140, 7, 386] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 67, 28, 140, 386] (by decide) (endgame 3 2 (by decide))
theorem node7 : Win 6 6 [14, 41, 84, 137, 386] := by
  apply moveCols [14, 137, 41, 84, 386] (by decide)
  apply rectangle [1] [0, 7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 84, 138, 13, 386] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [11, 41, 84, 140, 386] (by decide) node6
theorem node8 : Win 6 6 [14, 44, 81, 137, 386] := by
  apply moveCols [44, 81, 14, 137, 386] (by decide)
  apply rectangle [2, 3, 5] [0] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [14, 41, 84, 137, 386] (by decide) node7
  · exact moveCols [37, 88, 137, 14, 386] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [112, 13, 14, 137, 386] (by decide) (endgame 4 3 (by decide))
theorem node9 : Win 6 6 [14, 44, 81, 131, 392] := by
  apply moveCols [131, 392, 14, 44, 81] (by decide)
  apply rectangle [0] [3, 8] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [14, 44, 81, 138, 385] (by decide) node5
  · exact moveCols [14, 44, 81, 137, 386] (by decide) node8
theorem node10 : Win 6 6 [14, 37, 81, 138, 392] := by
  apply moveCols [37, 138, 14, 81, 392] (by decide)
  apply rectangle [0, 2] [1, 3] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [14, 38, 81, 137, 392] (by decide) node4
  · exact moveCols [14, 44, 81, 131, 392] (by decide) node9
  · exact moveCols [35, 81, 140, 14, 392] (by decide) (endgame 4 3 (by decide))
  · exact moveCols [14, 41, 81, 134, 392] (by decide) node1
theorem node11 : Win 6 6 [22, 37, 73, 138, 392] := by
  apply moveCols [22, 73, 37, 138, 392] (by decide)
  apply rectangle [1, 2, 4] [3] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [37, 67, 28, 138, 392] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 69, 26, 138, 392] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [14, 37, 81, 138, 392] (by decide) node10
theorem start : Win 6 6 (initial 6 6) := by
  exact moveCols [22, 37, 73, 138, 392] (by decide) node11
#print axioms start
end Ribbon.Game6_6
