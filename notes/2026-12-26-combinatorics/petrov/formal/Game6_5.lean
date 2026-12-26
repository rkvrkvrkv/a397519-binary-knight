import Ribbon
open Ribbon
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Ribbon.Game6_5
theorem node0 : Win 6 5 [28, 37, 42, 131, 392] := by
  apply moveCols [28, 131, 37, 42, 392] (by decide)
  apply rectangle [2, 3] [0, 1] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [42, 37, 134, 25, 392] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [37, 42, 133, 26, 392] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [42, 37, 138, 21, 392] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [37, 42, 137, 22, 392] (by decide) (endgame 0 0 (by decide))
theorem node1 : Win 6 5 [14, 37, 56, 131, 392] := by
  apply moveCols [14, 56, 37, 131, 392] (by decide)
  apply rectangle [1] [4, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [28, 37, 42, 131, 392] (by decide) node0
  · exact moveCols [37, 44, 131, 26, 392] (by decide) (endgame 0 0 (by decide))
theorem node2 : Win 6 5 [14, 37, 56, 138, 385] := by
  apply moveCols [138, 385, 14, 37, 56] (by decide)
  apply rectangle [1] [0, 8] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [37, 56, 137, 14, 386] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [14, 37, 56, 131, 392] (by decide) node1
theorem node3 : Win 6 5 [14, 41, 52, 138, 385] := by
  apply moveCols [41, 52, 14, 138, 385] (by decide)
  apply rectangle [0] [2, 4] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [49, 44, 138, 14, 385] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [14, 37, 56, 138, 385] (by decide) node2
theorem node4 : Win 6 5 [11, 41, 52, 140, 386] := by
  apply moveCols [11, 52, 41, 140, 386] (by decide)
  apply rectangle [1, 3] [2, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 50, 140, 13, 386] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 41, 22, 386, 140] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [41, 56, 140, 7, 386] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [35, 41, 28, 140, 386] (by decide) (endgame 3 2 (by decide))
theorem node5 : Win 6 5 [11, 41, 52, 134, 392] := by
  apply moveCols [11, 52, 41, 134, 392] (by decide)
  apply rectangle [1, 3] [4, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 38, 134, 25, 392] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [41, 41, 22, 134, 392] (by decide) (endgame 3 2 (by decide))
  · exact moveCols [41, 44, 134, 19, 392] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [35, 41, 28, 134, 392] (by decide) (endgame 3 2 (by decide))
theorem node6 : Win 6 5 [11, 41, 52, 138, 388] := by
  apply moveCols [138, 388, 11, 41, 52] (by decide)
  apply rectangle [1] [2, 8] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [11, 41, 52, 140, 386] (by decide) node4
  · exact moveCols [11, 41, 52, 134, 392] (by decide) node5
theorem node7 : Win 6 5 [7, 41, 52, 138, 392] := by
  apply moveCols [7, 392, 41, 52, 138] (by decide)
  apply rectangle [0, 1, 2] [3] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl
  all_goals rcases hy with rfl
  · exact moveCols [14, 41, 52, 138, 385] (by decide) node3
  · exact moveCols [41, 52, 138, 13, 386] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [11, 41, 52, 138, 388] (by decide) node6
theorem node8 : Win 6 5 [22, 37, 41, 138, 392] := by
  apply moveCols [22, 37, 41, 138, 392] (by decide)
  apply rectangle [1] [0, 5] (by decide) (by decide) (by decide)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl
  all_goals rcases hy with rfl | rfl
  · exact moveCols [41, 38, 138, 21, 392] (by decide) (endgame 0 0 (by decide))
  · exact moveCols [7, 41, 52, 138, 392] (by decide) node7
theorem start : Win 6 5 (initial 6 5) := by
  exact moveCols [22, 37, 41, 138, 392] (by decide) node8
#print axioms start
end Ribbon.Game6_5
