import Bound
import CollisionCount

/-!
Almost all unordered products of base-four words on digits 2 and 3
have a unique factor pair. Squares are included.

The public statements use only naturals. "collision_rate" is the
limsup kth-root bound √12, with rational comparison points.
"almost_all" is the epsilon definition with reciprocals of integers,
normalized by the actual number of unordered pairs in the table.
-/

namespace DP

theorem bernoulli_step (x y : Nat) (h : x < y) (n : Nat) :
    (x+n) * x^n ≤ x*y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (x+(n+1)) * x^(n+1) = ((x+n)*x + x) * x^n := by
        rw [← Nat.add_assoc, Nat.pow_succ', ← Nat.add_one_mul, Nat.mul_assoc]
      _ ≤ ((x+n)*x + (x+n))*x^n := Nat.mul_le_mul_right _ (by omega)
      _ = ((x+n)*x^n)*(x+1) := by rw [← Nat.mul_succ, Nat.succ_eq_add_one]; ac_rfl
      _ ≤ x*y^n*y := Nat.mul_le_mul ih h
      _ = x*y^(n+1) := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem power_gap (x y : Nat) (h : x < y) :
    ∃ r : Nat, 0 < r ∧ 2 * 4 * x^r ≤ y^r := by
  by_cases z : x=0
  · exact ⟨1,by decide,by simp [z]⟩
  refine ⟨7*x,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left (c:=x) _ (by omega)
  rw [← Nat.mul_assoc,show x*(2*4) = x+7*x by omega]
  exact bernoulli_step _ _ h _

theorem collision_finite (D : Nat) (hd : 0 < D) :
    ∃ C : Nat, ∀ k : Nat, 0 < k → ∃ T : Nat, T^D ≤ C*4^k ∧
      (collisionCount k)^2 ≤ 12288 * (k+1)^2 * T^2 * 12^k := by
  obtain ⟨C,h⟩ := collision_bound D hd
  refine ⟨C,?_⟩
  intro k hk
  obtain ⟨B,T,hc,ht,e⟩ := h k hk
  exact ⟨T,ht,Nat.le_trans (Nat.pow_le_pow_left (count_le_codes hk hc) 2) e⟩

/-- For every rational u/v strictly larger than √12, and every
    multiplier A, eventually A C_k ≤ (u/v)^k. -/
theorem collision_rate (u v : Nat) (h : 12 * v^2 < u^2) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * collisionCount k * v^k ≤ u^k := by
  obtain ⟨r,hr,hgap⟩ := power_gap _ _ h
  obtain ⟨C,hC⟩ := collision_finite (2*r) (by omega)
  obtain ⟨K,hK⟩ := geometric_absorption (A^2*12288) C 4 2 2 _ _ r hr hgap
  refine ⟨K+1,?_⟩
  intro k hk
  obtain ⟨T,ht,hb⟩ := hC k (by omega)
  apply le_of_pow_le (r:=2) (by decide)
  calc
    _ = A^2 * (collisionCount k)^2 * (v^2)^k := by
      rw [Nat.mul_pow,Nat.mul_pow, ← Nat.pow_mul v, Nat.mul_comm k 2, Nat.pow_mul]
    _ ≤ A^2 * (12288 * (k+1)^2 * T^2 * 12^k) * (v^2)^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ = (A^2*12288) * (k+1)^2 * T^2 * (12*v^2)^k := by
      rw [Nat.mul_pow 12]; ac_rfl
    _ ≤ (u^2)^k := hK k T (by omega) ht
    _ = (u^k)^2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]

theorem loss_rate (u v : Nat) (h : 12 * v^2 < u^2) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * loss (pairs k) * v^k ≤ u^k ∧
      A * ambiguous (pairs k) * v^k ≤ u^k := by
  obtain ⟨K,hK⟩ := collision_rate u v h (A*2)
  refine ⟨K+1,?_⟩
  intro k hk
  have he := hK k (by omega)
  rw [Nat.mul_assoc A 2] at he
  have hn := loss_le_count (by omega : 0 < k)
  have ha := ambiguous_le_count (by omega : 0 < k)
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (by omega))) he,
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A ha)) he⟩

theorem four_le_twice_table (k : Nat) : 4^k ≤ 2*(pairs k).length := by
  rw [pairs_length,show 4^k = 2^k * 2^k from Nat.mul_pow 2 2 k,Nat.mul_add,Nat.mul_one]
  have := Nat.two_pow_pos k
  omega

/-- The original public question, in the normalization L_k = o(4^k). -/
theorem little_o (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * (2^k * (2^k+1) / 2 - (distinctProducts (pairs k)).length) ≤ 4^k := by
  obtain ⟨K,hK⟩ := loss_rate 4 1 (by decide) A
  refine ⟨K, fun k hk => ?_⟩
  simpa only [loss, pairs_length, Nat.one_pow, Nat.mul_one] using (hK k hk).1

/-- Among uniformly sampled unordered pairs, the probability of
    non-uniqueness tends to zero, counted on the pairs themselves. -/
theorem almost_all (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * ambiguous (pairs k) ≤ (pairs k).length := by
  obtain ⟨K,hK⟩ := loss_rate 4 1 (by decide) (2*A)
  refine ⟨K, fun k hk => ?_⟩
  have H := Nat.le_trans (hK k hk).2 (four_le_twice_table k)
  rw [Nat.one_pow,Nat.mul_one,Nat.mul_assoc] at H
  exact Nat.le_of_mul_le_mul_left H (by decide)

end DP
