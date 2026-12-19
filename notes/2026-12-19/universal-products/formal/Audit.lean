import UBinary
import UVarying
import U61SliceRate
import UMain
import UFibonacci
import UZeroRate
import UBridge
#print axioms DP.Gen.mem_words
#print axioms DP.Gen.words_length
#print axioms DP.Gen.mem_pairs
#print axioms DP.Gen.pairs_length
#print axioms DP.Gen.four_le_eight_table
#print axioms DP.Gen.mem_collisions
#print axioms DP.Gen.collisions_nodup
#print axioms DP.Gen.loss_le_count
#print axioms DP.Gen.ambiguous_le_count
#print axioms DP.Gen.comparison_power
#print axioms DP.Gen.Comparison.partition
#print axioms DP.Gen.same_rates
#print axioms DP.Gen.growth_cuts
#print axioms DP.Gen.ZeroRate.golden_lower
#print axioms DP.Gen.ZeroRate.square_lower
#print axioms DP.Gen.ZeroRate.collision_lower
#print axioms DP.Gen.Rate.numerical_all_three
#print axioms DP.Gen.Rate.beyond_nine_fourths
#print axioms DP.Gen.collision_rate_uniform
#print axioms DP.Gen.collision_finite
#print axioms DP.Gen.collision_rate
#print axioms DP.Gen.little_o
#print axioms DP.Gen.almost_all
#print axioms DP.Gen.loss_rate
#print axioms DP.Gen.Rate.collision_lower
#print axioms DP.Gen.untrim_codes
#print axioms DP.Gen.joint_short
#print axioms DP.Gen.Offset.resolve
#print axioms DP.Gen.tail_codes_fib
open DP.Gen
example : collisionCount 3 0 2 3 = 0 := by decide
example : (pairs 6 0 3 2).length = 3 := by decide
example : (pairs 6 1 3 2).length = 10 := by decide
example : words 6 0 3 2 = [18,21] := by decide
example : (5476,4292,4292,3364) ∈ collisions 3 1 2 8 := by
  apply (mem_collisions (by decide : 0 < 8) (by decide : 2 ≤ 3) (by decide : 1 < 2) (by decide : 2 < 3)).mpr
  unfold Collision
  simp [Allowed, Nat.forall_lt_succ_right] <;> decide
example : DP.Gen.RootLower (DP.Gen.collisionCount 6 0 3) (16180339^2) (10000000^2) :=
  (DP.Gen.ZeroRate.golden_lower (by decide : 3 ≤ 6) (by decide : 0 < 3)
    (by decide : 3 < 6) 16180339 10000000 (by decide) (by decide)).1
example : maxTau 13 = 6 := by decide
example : (16058,15022,11966,11194) ∈ collisions 4 2 3 7 := by
  apply (mem_collisions (by decide : 0 < 7) (by decide : 2 ≤ 4) (by decide : 2 < 3) (by decide : 3 < 4)).mpr
  unfold Collision
  simp [Allowed, Nat.forall_lt_succ_right] <;> decide
#print axioms DP.Gen.Binary.rate
#print axioms DP.Gen.Binary.positive_fraction
#print axioms DP.Gen.Binary.loss_lower
#print axioms DP.Gen.Fixed.collisions_bound
#print axioms DP.Gen.Fixed.pairs_bound
#print axioms DP.Gen.Fixed.sharp
#print axioms DP.Gen.Fixed.varying_sharp
#print axioms DP.Gen.Fixed.varying_upper
#print axioms DP.Gen.Fixed.singleton_sharp
#print axioms DP.Gen.RatioPairs.eq_slice
#print axioms DP.Gen.Rate.ratioCount_eq
#print axioms DP.Gen.Rate.ratio_upper
#print axioms DP.Gen.Rate.ratio_bracket
#print axioms DP.Gen.Rate.ratio_numerical
#print axioms DP.Gen.Rate.ratioCollisions_eq
#print axioms DP.Gen.Rate.ratioCount_le_collisions
#print axioms DP.Gen.Rate.slice_bracket
#print axioms DP.Gen.Rate.slice_numerical
#print axioms DP.Gen.Rate.slice_lower
