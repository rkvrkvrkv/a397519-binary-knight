import UBound
import URateCuts

/-!
Almost-all uniqueness for every fixed base and two-digit alphabet.
The statements compare integer sequences directly, using every positive
integer multiplier for the little-o quantifier. No real-number library.
-/
namespace DP.Gen

/-- For any fixed b, the threshold K is uniform in the two allowed digits. -/
theorem collision_rate_uniform (b u v : Nat) (hb : 3 ≤ b) (h : 12 * v^2 < u^2) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → ∀ d e : Nat, d < e → e < b →
      A * collisionCount b d e k * v^k ≤ u^k := by
  obtain ⟨K',hK'⟩ := absorb_constant _ _ (2*b) h
  let r := K'+1
  have hr : 0 < r := by omega
  obtain ⟨C,hC⟩ := maxTau_bound (2*r) (by omega)
  obtain ⟨K,hK⟩ := geometric_absorption (A^2*144) C b 0 2 _ _ r hr (hK' r (by omega))
  refine ⟨K+1,?_⟩
  intro k hk d e hd he
  have ht := hK k (maxTau (b^k)) (by omega) (hC (b^k))
  rw [Nat.pow_zero,Nat.mul_one] at ht
  apply le_of_pow_le (r:=2) (by decide)
  calc
    _ = A^2 * (collisionCount b d e k)^2 * (v^2)^k := by
        rw [Nat.mul_pow,Nat.mul_pow, ← Nat.pow_mul v, Nat.mul_comm k 2, Nat.pow_mul]
    _ ≤ A^2 * (144 * (maxTau (b^k))^2 * 12^k) * (v^2)^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (collision_finite hb hd he (by omega)))
    _ = (A^2*144) * (maxTau (b^k))^2 * (12*v^2)^k := by
        rw [Nat.mul_pow 12]; ac_rfl
    _ ≤ (u^2)^k := ht
    _ = (u^k)^2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]

variable {b d e : Nat}

/-- Every strict rational upper comparison above √12 works for the
    number of collisions, in every two-digit alphabet. -/
theorem collision_rate (hb : 3 ≤ b) (hd : d < e) (he : e < b)
    (u v : Nat) (h : 12*v^2 < u^2) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → A * collisionCount b d e k * v^k ≤ u^k := by
  obtain ⟨K,hK⟩ := collision_rate_uniform b u v hb h A
  exact ⟨K,fun k hk => hK k hk d e hd he⟩

theorem loss_rate (hb : 3 ≤ b) (hd : d < e) (he : e < b)
    (u v : Nat) (h : 12*v^2 < u^2) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * loss (pairs b d e k) * v^k ≤ u^k ∧
      A * ambiguous (pairs b d e k) * v^k ≤ u^k := by
  obtain ⟨K,hK⟩ := collision_rate hb hd he u v h (A*2)
  refine ⟨K+1,?_⟩
  intro k hk
  have hu := hK k (by omega)
  rw [Nat.mul_assoc A 2] at hu
  have hn := loss_le_count (by omega : 0 < k) (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he
  have ha := ambiguous_le_count (by omega : 0 < k) (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (by omega))) hu,
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A ha)) hu⟩

/-- N equals 2^k when both digits are positive, and 2^(k−1) otherwise. -/
theorem little_o (hb : 3 ≤ b) (hd : d < e) (he : e < b) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * (wordCount d k * (wordCount d k+1) / 2 -
           (distinctProducts (pairs b d e k)).length) ≤ 4^k := by
  obtain ⟨K,hK⟩ := loss_rate hb hd he 4 1 (by decide) A
  refine ⟨K+1,?_⟩
  intro k hk
  simpa only [loss, pairs_length (by omega : 0<k) (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he, Nat.one_pow, Nat.mul_one]
    using (hK k (by omega)).1

/-- Probability of ambiguity among unordered pairs including squares is
    eventually smaller than any prescribed positive reciprocal. -/
theorem almost_all (hb : 3 ≤ b) (hd : d < e) (he : e < b) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * ambiguous (pairs b d e k) ≤ (pairs b d e k).length := by
  obtain ⟨K,hK⟩ := loss_rate hb hd he 4 1 (by decide) (8*A)
  refine ⟨K+1,?_⟩
  intro k hk
  have H := Nat.le_trans (hK k (by omega)).2 (four_le_eight_table (by omega) (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he)
  rw [Nat.one_pow,Nat.mul_one,Nat.mul_assoc] at H
  exact Nat.le_of_mul_le_mul_left H (by decide)

end DP.Gen
