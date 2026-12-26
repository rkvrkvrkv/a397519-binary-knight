import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game5_5
theorem node0 : Win 5 5 [26, 37, 38, 137, 152] := by
  apply moveCols [38, 137, 26, 37, 152] (by decide)
  apply rectangle [1, 2] [0, 3] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [37, 37, 138, 26, 152] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 44, 131, 26, 152] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [35, 37, 140, 26, 152] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 42, 133, 26, 152] (by decide) (endgame 0 0 (by decide))
theorem node1 : Win 5 5 [14, 38, 49, 137, 152] := by
  apply moveCols [14, 49, 38, 137, 152] (by decide)
  apply rectangle [1, 2, 3] [4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [38, 35, 137, 28, 152] (by decide) (endgame 2 1 (by decide))
  · exact moveCols [26, 37, 38, 137, 152] (by decide) node0
  · exact moveCols [38, 41, 137, 22, 152] (by decide) (endgame 2 3 (by decide))
theorem node2 : Win 5 5 [14, 44, 49, 137, 146] := by
  apply moveCols [14, 146, 44, 49, 137] (by decide)
  apply rectangle [2] [4, 7] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [49, 44, 134, 26, 137] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [49, 44, 138, 22, 137] (by decide) (endgame 0 0 (by decide))
theorem node3 : Win 5 5 [14, 44, 49, 131, 152] := by
  apply moveCols [131, 152, 14, 44, 49] (by decide)
  apply rectangle [0] [3, 4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [49, 44, 138, 14, 145] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [14, 44, 49, 137, 146] (by decide) node2
theorem node4 : Win 5 5 [14, 41, 49, 134, 152] := by
  apply moveCols [14, 49, 41, 134, 152] (by decide)
  apply rectangle [1] [0, 4, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl | rfl
  · exact moveCols [41, 50, 152, 13, 134] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [35, 41, 28, 134, 152] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [41, 44, 134, 19, 152] (by decide) (endgame 0 0 (by decide))
theorem node5 : Win 5 5 [14, 37, 49, 138, 152] := by
  apply moveCols [37, 138, 14, 49, 152] (by decide)
  apply rectangle [0, 2] [1, 3] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [14, 38, 49, 137, 152] (by decide) node1
  · exact moveCols [14, 44, 49, 131, 152] (by decide) node3
  · exact moveCols [35, 49, 140, 14, 152] (by decide) (endgame 4 3 (by decide))
  · exact moveCols [14, 41, 49, 134, 152] (by decide) node4
theorem node6 : Win 5 5 [22, 37, 41, 138, 152] := by
  apply moveCols [22, 41, 37, 138, 152] (by decide)
  apply rectangle [1, 2, 4] [3] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [35, 37, 28, 138, 152] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 37, 26, 138, 152] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [14, 37, 49, 138, 152] (by decide) node5
theorem start : Win 5 5 (initial 5 5) := by
  exact moveCols [22, 37, 41, 138, 152] (by decide) node6
#print axioms start
end Ribbon.Game5_5
