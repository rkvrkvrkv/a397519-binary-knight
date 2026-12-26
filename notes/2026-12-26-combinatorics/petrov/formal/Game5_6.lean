import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game5_6
theorem node0 : Win 5 6 [21, 37, 74, 138, 152] := by
  apply moveCols [37, 74, 21, 138, 152] (by decide)
  apply rectangle [5] [1, 3, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [104, 7, 21, 138, 152] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [98, 13, 21, 138, 152] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [42, 69, 138, 21, 152] (by decide) (endgame 3 2 (by decide))
theorem node1 : Win 5 6 [14, 44, 81, 138, 145] := by
  apply moveCols [44, 81, 14, 138, 145] (by decide)
  apply rectangle [5] [0, 4, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [112, 13, 14, 138, 145] (by decide) (endgame 4 3 (by decide))
  · exact moveCols [97, 28, 14, 138, 145] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [49, 76, 138, 14, 145] (by decide) (endgame 0 0 (by decide))
theorem node2 : Win 5 6 [28, 38, 81, 137, 138] := by
  apply moveCols [38, 81, 28, 137, 138] (by decide)
  apply rectangle [5] [0, 4, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [112, 7, 28, 137, 138] (by decide) (endgame 4 2 (by decide))
  · exact moveCols [97, 22, 28, 137, 138] (by decide) (endgame 2 4 (by decide))
  · exact moveCols [49, 70, 138, 28, 137] (by decide) (endgame 0 0 (by decide))
theorem node3 : Win 5 6 [22, 44, 81, 137, 138] := by
  apply moveCols [44, 81, 22, 137, 138] (by decide)
  apply rectangle [5] [0, 4, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [112, 13, 22, 137, 138] (by decide) (endgame 4 2 (by decide))
  · exact moveCols [97, 28, 22, 137, 138] (by decide) (endgame 2 4 (by decide))
  · exact moveCols [49, 76, 138, 22, 137] (by decide) (endgame 0 0 (by decide))
theorem node4 : Win 5 6 [14, 52, 81, 137, 138] := by
  apply moveCols [14, 52, 81, 137, 138] (by decide)
  apply rectangle [1] [4, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [28, 38, 81, 137, 138] (by decide) node2
  · exact moveCols [22, 44, 81, 137, 138] (by decide) node3
theorem node5 : Win 5 6 [13, 41, 82, 138, 148] := by
  apply moveCols [138, 148, 13, 41, 82] (by decide)
  apply rectangle [1] [2, 4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 82, 140, 13, 146] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 82, 152, 13, 134] (by decide) (endgame 0 0 (by decide))
theorem node6 : Win 5 6 [19, 41, 76, 138, 148] := by
  apply moveCols [138, 148, 19, 41, 76] (by decide)
  apply rectangle [1] [2, 4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 76, 146, 19, 140] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 76, 134, 19, 152] (by decide) (endgame 0 0 (by decide))
theorem node7 : Win 5 6 [14, 41, 81, 138, 148] := by
  apply moveCols [14, 81, 41, 138, 148] (by decide)
  apply rectangle [1] [0, 4, 6] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [13, 41, 82, 138, 148] (by decide) node5
  · exact moveCols [41, 67, 28, 138, 148] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [19, 41, 76, 138, 148] (by decide) node6
theorem node8 : Win 5 6 [14, 37, 81, 138, 152] := by
  apply moveCols [37, 152, 14, 81, 138] (by decide)
  apply rectangle [0, 2] [3, 4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [14, 44, 81, 138, 145] (by decide) node1
  · exact moveCols [14, 52, 81, 137, 138] (by decide) node4
  · exact moveCols [14, 41, 81, 138, 148] (by decide) node7
  · exact moveCols [49, 81, 14, 138, 140] (by decide) (endgame 4 3 (by decide))
theorem node9 : Win 5 6 [22, 37, 73, 138, 152] := by
  apply moveCols [22, 73, 37, 138, 152] (by decide)
  apply rectangle [1, 2, 4] [3] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [37, 67, 28, 138, 152] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 69, 26, 138, 152] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [14, 37, 81, 138, 152] (by decide) node8
theorem start : Win 5 6 (initial 5 6) := by
  exact moveCols [22, 37, 73, 138, 152] (by decide) node9
#print axioms start
end Ribbon.Game5_6
