import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game7_5
theorem node0 : Win 7 5 [14, 49, 52, 138, 265] := by
  apply moveCols [14, 52, 49, 138, 265] (by decide)
  apply rectangle [1] [4, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [49, 38, 138, 28, 265] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [49, 44, 138, 22, 265] (by decide) (endgame 0 0 (by decide))
theorem node1 : Win 7 5 [14, 41, 49, 140, 274] := by
  apply moveCols [14, 49, 41, 140, 274] (by decide)
  apply rectangle [1, 3] [0, 4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 50, 140, 13, 274] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [35, 41, 28, 140, 274] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [41, 56, 140, 7, 274] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 41, 22, 274, 140] (by decide) (endgame 3 4 (by decide))
theorem node2 : Win 7 5 [14, 41, 49, 152, 262] := by
  apply moveCols [14, 49, 41, 152, 262] (by decide)
  apply rectangle [1, 3] [0, 4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 50, 152, 13, 262] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [35, 41, 28, 152, 262] (by decide) (endgame 3 4 (by decide))
  · exact moveCols [41, 56, 152, 7, 262] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 41, 22, 262, 152] (by decide) (endgame 3 2 (by decide))
theorem node3 : Win 7 5 [14, 41, 49, 146, 268] := by
  apply moveCols [14, 49, 41, 146, 268] (by decide)
  apply rectangle [1, 3] [4, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [35, 41, 28, 146, 268] (by decide) (endgame 3 4 (by decide))
  · exact moveCols [41, 44, 146, 19, 268] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 41, 22, 146, 268] (by decide) (endgame 3 4 (by decide))
  · exact moveCols [41, 38, 146, 25, 268] (by decide) (endgame 0 0 (by decide))
theorem node4 : Win 7 5 [14, 41, 49, 138, 276] := by
  apply moveCols [138, 276, 14, 41, 49] (by decide)
  apply rectangle [1, 3, 7] [4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [14, 41, 49, 152, 262] (by decide) node2
  · exact moveCols [14, 41, 49, 146, 268] (by decide) node3
  · exact moveCols [41, 49, 26, 14, 388] (by decide) (endgame 3 4 (by decide))
theorem node5 : Win 7 5 [14, 37, 49, 138, 280] := by
  apply moveCols [37, 280, 14, 49, 138] (by decide)
  apply rectangle [0, 2] [3, 4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [49, 44, 138, 14, 273] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [14, 49, 52, 138, 265] (by decide) node0
  · exact moveCols [14, 41, 49, 138, 276] (by decide) node4
  · exact moveCols [49, 49, 14, 138, 268] (by decide) (endgame 4 3 (by decide))
theorem node6 : Win 7 5 [22, 37, 41, 138, 280] := by
  apply moveCols [22, 41, 37, 138, 280] (by decide)
  apply rectangle [1, 2, 4] [3] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [35, 37, 28, 138, 280] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [37, 37, 26, 138, 280] (by decide) (endgame 2 3 (by decide))
  · exact moveCols [14, 37, 49, 138, 280] (by decide) node5
theorem start : Win 7 5 (initial 7 5) := by
  exact moveCols [22, 37, 41, 138, 280] (by decide) node6
#print axioms start
end Ribbon.Game7_5
