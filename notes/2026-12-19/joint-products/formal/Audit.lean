import Main
import Square
import ZeroAlpha
import Ternary

#print axioms DP.collision_rate
#print axioms DP.loss_rate
#print axioms DP.little_o
#print axioms DP.almost_all
#print axioms DP.mem_pairs
#print axioms DP.mem_collisions
#print axioms DP.pairs_length
#print axioms DP.mem_distinctProducts
#print axioms DP.hasAlternative_iff
#print axioms DP.ambiguous_le_count
#print axioms DP.loss_le_count

open DP
example : (16058,15022,11966,11194) ∈ collisions 7 := by
  apply (mem_collisions (by decide : 0 < 7)).mpr
  unfold Collision
  simp only [Word, Nat.forall_lt_succ_right]
  decide

example : collisionCount 2 = 0 := by decide
example : 16058 * 11194 = 15022 * 11966 := by decide
example : ∃ K : Nat, ∀ k : Nat, K ≤ k →
    collisionCount k * 1000^k ≤ 3465^k := by
  simpa only [Nat.one_mul] using collision_rate 3465 1000 (by decide) 1
#print axioms DP.Digital.gap_separation
#print axioms DP.Digital.no_square
#print axioms DP.Digital.allowed_iff_word
#print axioms DP.Digital.base_three_example
#print axioms DP.collision_strict
#print axioms DP.squareCount_zero
#print axioms DP.fourCount_eq

#print axioms DP.Digital.square_classification
#print axioms DP.Digital.ternary_family
#print axioms DP.pairs_nodup
#print axioms DP.collisions_nodup
#print axioms DP.distinctProducts_nodup
#print axioms DP.collision_finite
