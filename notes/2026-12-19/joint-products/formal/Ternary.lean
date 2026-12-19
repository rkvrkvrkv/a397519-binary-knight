import NoSquare

/-!
A fixed-length counterexample over any alphabet repeats at all
positive multiples of its length. In particular ternary words
over {1,2} give counterexamples at lengths 8, 16, 24, ...
-/

namespace DP.Digital

/-- Concatenation, with the low block first in the formula. -/
theorem Allowed.append {b d e u v x y : Nat} (hb : 0 < b) (hv : 0 < v)
    (hx : Allowed b d e u x) (hy : Allowed b d e v y) :
    Allowed b d e (u+v) (x + b^u*y) := by
  refine ⟨?_,?_,?_⟩
  · rw [show u+v-1 = u+(v-1) by omega, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hy.1) (Nat.le_add_left _ _)
  · rw [Nat.pow_add]
    have h := Nat.mul_le_mul_left (b^u) hy.2.1
    rw [Nat.mul_succ] at h
    have := hx.2.1
    omega
  · intro i hi
    by_cases h : i < u
    · have eq : (x + b^u*y) / b^i % b = x / b^i % b := by
        rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x,
          ← Nat.pow_succ, ← Nat.mod_mod_of_dvd (x + b^u*y) (Nat.pow_dvd_pow b h),
          Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow b h)]
      rw [eq]
      exact hx.2.2 i h
    · have eq : (x + b^u*y) / b^i = y / b^(i-u) := by
        conv => lhs; arg 2; rw [show i = u+(i-u) by omega, Nat.pow_add]
        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos hb),
          Nat.div_eq_of_lt hx.2.1, Nat.zero_add]
      rw [eq]
      exact hy.2.2 _ (by omega)

/-- Geometric series with n+1 terms. -/
def blocks (b k : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => 1 + b^k * blocks b k n

theorem Allowed.repeat_blocks {b d e k x : Nat} (hb : 0 < b) (hk : 0 < k)
    (hx : Allowed b d e k x) (n : Nat) :
    Allowed b d e (k*(n+1)) (blocks b k n*x) := by
  induction n with
  | zero => simpa [blocks] using hx
  | succ n ih =>
    rw [blocks, Nat.add_mul, Nat.one_mul, Nat.mul_assoc,
      Nat.mul_succ k (n+1), Nat.add_comm (k*(n+1))]
    exact hx.append hb (Nat.mul_pos hk (Nat.succ_pos n)) ih

theorem ternary_family (n : Nat) :
    ∃ x y z, Allowed 3 1 2 (8*(n+1)) x ∧ Allowed 3 1 2 (8*(n+1)) y ∧
      Allowed 3 1 2 (8*(n+1)) z ∧ y < x ∧ z < y ∧ x*z = y*y := by
  obtain ⟨hx,hy,hz,hxy,hyz,eq⟩ := base_three_example
  have pos : 0 < blocks 3 8 n := by cases n <;> simp [blocks] <;> omega
  refine ⟨_,_,_,hx.repeat_blocks (by decide) (by decide) n,
    hy.repeat_blocks (by decide) (by decide) n, hz.repeat_blocks (by decide) (by decide) n,
    Nat.mul_lt_mul_of_pos_left hxy pos, Nat.mul_lt_mul_of_pos_left hyz pos, ?_⟩
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm _ 4292, eq]

end DP.Digital
