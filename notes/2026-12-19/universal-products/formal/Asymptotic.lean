import Divisors

/-!
Absorbing subexponential factors via natural-number inequalities.

The statements use only integer parameters and include all constants.
The last two theorems specialize the general lemma to the base-four
digit-product setting, with an explicit optional geometric saving.
-/

namespace DP

theorem le_of_pow_le {r a b : Nat} (hr : 0 < r)
    (h : a ^ r ≤ b ^ r) : a ≤ b :=
  Nat.le_of_not_lt (fun h' => Nat.not_lt_of_le h (Nat.pow_lt_pow_left h' (by omega)))

/-- Exponential growth eventually dominates a fixed polynomial.
Squaring turns the constant overhead in exponent_bound into an
extra factor absorbed by the second copy of 2^k. -/
theorem polynomial_bound (A d : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → A * (k+1)^d ≤ 2^k := by
  refine ⟨A^2 * (d*2+1)^(d*2), ?_⟩
  intro k hk
  have hc : A^2 * (d*2+1)^(d*2) ≤ 2^k := Nat.le_trans hk (Nat.le_of_lt Nat.lt_two_pow_self)
  apply le_of_pow_le (r := 2) (by decide)
  calc
    (A * (k+1)^d)^2 = A^2 * (k+1)^(d*2) := by rw [Nat.mul_pow, Nat.pow_mul]
    _ ≤ A^2 * ((d*2+1)^(d*2) * 2^k) := Nat.mul_le_mul_left _ (Divisor.exponent_bound _ _)
    _ = (A^2 * (d*2+1)^(d*2)) * 2^k := by rw [Nat.mul_assoc]
    _ ≤ 2^k * 2^k := Nat.mul_le_mul_right _ hc
    _ = (2^k)^2 := (Nat.pow_two _).symm

/-- A rational-rate comparison. The input bound T^(u*r) ≤ C*b^k
can be obtained from divisor_bound for numbers at most b^k. -/
theorem geometric_absorption (A C b d u z y r : Nat)
    (hr : 0 < r) (hgap : 2 * b * z^r ≤ y^r) :
    ∃ K : Nat, ∀ k T : Nat, K ≤ k → T^(u*r) ≤ C * b^k →
      A * (k+1)^d * T^u * z^k ≤ y^k := by
  obtain ⟨K,hK⟩ := polynomial_bound (A^r * C) (d*r)
  refine ⟨K, ?_⟩
  intro k T hk ht
  apply le_of_pow_le hr
  calc
    (A * (k+1)^d * T^u * z^k)^r =
        (A^r * (k+1)^(d*r)) * T^(u*r) * (z^r)^k := by
          rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.pow_mul _ d r,
            Nat.pow_mul _ u r, ← Nat.pow_mul z k r, Nat.mul_comm k r, Nat.pow_mul]
    _ ≤ (A^r * (k+1)^(d*r)) * (C * b^k) * (z^r)^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
    _ = (A^r*C * (k+1)^(d*r)) * b^k * (z^r)^k := by ac_rfl
    _ ≤ 2^k * b^k * (z^r)^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hK k hk))
    _ = (2 * b * z^r)^k := by rw [Nat.mul_pow, Nat.mul_pow]
    _ ≤ (y^r)^k := Nat.pow_le_pow_left hgap _
    _ = (y^k)^r := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]

theorem asymptotic (A C : Nat) :
    ∃ K : Nat, ∀ k T : Nat, K ≤ k → T^32 ≤ C * 4^k →
      A * (k+1)^2 * T^2 * 3^k ≤ 4^k :=
  geometric_absorption A C 4 2 2 3 4 16 (by decide) (by decide)

/-- The normalized estimate in the preceding lemma even decays
at least geometrically as (7/8)^k, after an initial segment. -/
theorem asymptotic_geometric (A C : Nat) :
    ∃ K : Nat, ∀ k T : Nat, K ≤ k → T^32 ≤ C * 4^k →
      A * (k+1)^2 * T^2 * 3^k * 8^k ≤ 4^k * 7^k := by
  obtain ⟨K,hK⟩ := geometric_absorption A C 4 2 2 (3*8) (4*7) 16 (by decide) (by decide)
  refine ⟨K, ?_⟩
  intro k T hk ht
  have h := hK k T hk ht
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_assoc] at h
  exact h

end DP
