import Init

/-!
# Products in a short interval immediately below a large integer

For M > H² and offsets in [0,H], all unordered products of two numbers
M-x are different, except for switching the two factors. This proves an
exact padded variant of the digit-set problem. No claim is made here
about the unpadded asymptotic conjecture or membership in A397519.
-/

namespace NearTop

theorem expansion {M x y : Nat} (hx : x ≤ M) (hy : y ≤ M) :
    (M-x)*(M-y) + M*(x+y) = M*M + x*y := by
  have one : (M-x)*(M-y) + (M-x)*y = (M-x)*M := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hy]
  have two : (M-x)*y + x*y = M*y := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hx]
  have three : (M-x)*M + M*x = M*M := by
    rw [Nat.mul_comm M x, ← Nat.add_mul, Nat.sub_add_cancel hx]
  rw [Nat.mul_add]
  omega

theorem sumProduct {x y u v : Nat} (s : x+y = u+v) (p : x*y = u*v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  by_cases e : x = u
  · exact .inl ⟨e, by omega⟩
  right
  by_cases h : x < u
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
    have hy : y = v+d := by omega
    rw [hy, hd, Nat.mul_add, Nat.add_mul] at p
    have e : d*x = d*v := by rw [Nat.mul_comm]; omega
    have := Nat.mul_left_cancel (show d > 0 by omega) e
    omega
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show u ≤ x by omega)
    have hv : v = y+d := by omega
    rw [hv, hd, Nat.mul_add, Nat.add_mul] at p
    have e : d*y = d*u := by rw [Nat.mul_comm d u]; omega
    have := Nat.mul_left_cancel (show d > 0 by omega) e
    omega

theorem productUnique {M H x y u v : Nat} (large : H*H < M)
    (hx : x ≤ H) (hy : y ≤ H) (hu : u ≤ H) (hv : v ≤ H)
    (eq : (M-x)*(M-y) = (M-u)*(M-v)) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hh : H ≤ M := by
    by_cases h : H = 0
    · omega
    · have h1 := Nat.mul_le_mul_left H (show 1 ≤ H by omega)
      rw [Nat.mul_one] at h1
      omega
  have a := expansion (M := M) (Nat.le_trans hx hh) (Nat.le_trans hy hh)
  have b := expansion (M := M) (Nat.le_trans hu hh) (Nat.le_trans hv hh)
  have bound1 := Nat.mul_le_mul hx hy
  have bound2 := Nat.mul_le_mul hu hv
  have s : x+y = u+v := by
    by_cases h : x+y < u+v
    · have step := Nat.mul_le_mul_left M (show x+y+1 ≤ u+v by omega)
      rw [Nat.mul_succ] at step
      omega
    by_cases h' : u+v < x+y
    · have step := Nat.mul_le_mul_left M (show u+v+1 ≤ x+y by omega)
      rw [Nat.mul_succ] at step
      omega
    omega
  rw [s] at a
  exact sumProduct s (by omega)

/-- Fill the upper h binary positions with ones. The low h bits may vary freely. -/
theorem padded {h x y u v : Nat} (hh : 1 ≤ h)
    (hx : x < 2^h) (hy : y < 2^h) (hu : u < 2^h) (hv : v < 2^h)
    (eq : (2^(h+h)-1-x)*(2^(h+h)-1-y) = (2^(h+h)-1-u)*(2^(h+h)-1-v)) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have p := Nat.lt_two_pow_self (n := h)
  apply productUnique (M := 2^(h+h)-1) (H := 2^h-1) _ (by omega) (by omega)
    (by omega) (by omega) eq
  have f := expansion (M := 2^h) (x := 1) (y := 1) (by omega) (by omega)
  rw [Nat.pow_add]
  omega

end NearTop

#print axioms NearTop.productUnique
#print axioms NearTop.padded
