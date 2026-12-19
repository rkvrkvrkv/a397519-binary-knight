import NoSquare

/-! No square collisions with the ternary alphabet {0,e}.  Stripping
individual powers of 3 preserves the product identity.  The first
differing low digit of a normalized triple cannot occur. -/

namespace DP.Digital

private def Bits (e x : Nat) : Prop :=
  ∀ i, x / 3^i % 3 = 0 ∨ x / 3^i % 3 = e

private theorem all_bits {e k x : Nat} (h : Allowed 3 0 e k x) : Bits e x := by
  intro i
  by_cases hi : i < k
  · exact h.2.2 i hi
  · have hlt : x < 3^i := Nat.lt_of_lt_of_le h.2.1
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact Or.inl (by rw [Nat.div_eq_of_lt hlt])

private theorem normalize {e x : Nat} (hx : 0 < x) (h : Bits e x) :
    ∃ t u, x = 3^t * u ∧ u%3 = e ∧ Bits e u := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x % 3 = 0
    · have hnext : Bits e (x/3) := by
        intro i
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
        exact h (i+1)
      obtain ⟨t,u,rep,lo,bits⟩ := ih (x/3) (by omega) (by omega) hnext
      refine ⟨t+1,u,?_,lo,bits⟩
      rw [Nat.pow_succ', Nat.mul_assoc, ← rep]
      omega
    · have h0 := h 0
      simp only [Nat.pow_zero, Nat.div_one] at h0
      exact ⟨0,x,by simp,h0.resolve_left hz,h⟩

private theorem balance {i j a c : Nat} (ha : a%3 ≠ 0) (hc : c%3 ≠ 0)
    (h : 3^i * a = 3^j * c) : a = c := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at h
      rw [h, Nat.mul_mod_right] at ha
      contradiction
  | succ i ih =>
    cases j with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at h
      rw [← h, Nat.mul_mod_right] at hc
      contradiction
    | succ j =>
      rw [Nat.pow_succ', Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc] at h
      exact ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h)

private theorem residues {e a b c : Nat} (he : e=1 ∨ e=2)
    (dx : a=0 ∨ a=e) (dy : b=0 ∨ b=e) (dz : c=0 ∨ c=e)
    (h : (e*a%3 + e*c%3)%3 = (e*b%3 + e*b%3)%3) : a=b ∧ b=c := by
  rcases he with rfl | rfl <;> rcases dx with rfl | rfl <;>
    rcases dy with rfl | rfl <;> rcases dz with rfl | rfl <;> revert h <;> decide

private theorem unit_eq {e x y z : Nat} (he : e=1 ∨ e=2)
    (hx : x%3 = e) (hy : y%3 = e) (hz : z%3 = e)
    (bx : Bits e x) (byy : Bits e y) (bz : Bits e z)
    (h : x*z = y*y) : x = y := by
  have step (i : Nat) : x % 3^i = y % 3^i ∧ y % 3^i = z % 3^i := by
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      have lin : z*x + y*z = z*y + y*y := by
        rw [Nat.mul_comm z x, h, Nat.mul_comm z y, Nat.add_comm]
      have split (a r : Nat) : a*r = a*(r % 3^i) + 3^i*(a*(r / 3^i)) := by
        rw [Nat.mul_left_comm (3^i), ← Nat.mul_add, Nat.mod_add_div]
      rw [split z x, split y z, split z y, split y y, ih.1, ih.2] at lin
      rw [Nat.add_add_add_comm, Nat.add_add_add_comm (z * _) (3^i * (z * _)),
          ← Nat.mul_add, ← Nat.mul_add] at lin
      have hh := Nat.eq_of_mul_eq_mul_left (by exact Nat.pow_pos (by decide : 0 < 3))
        (Nat.add_left_cancel lin)
      have hm := congrArg (· % 3) hh
      dsimp only at hm
      rw [Nat.add_mod, Nat.add_mod (z * (y / 3^i)), Nat.mul_mod, Nat.mul_mod y,
        Nat.mul_mod z (y / 3^i), Nat.mul_mod y (y / 3^i), hz, hy] at hm
      have dx := bx i
      have dy := byy i
      have dz := bz i
      have next : x/3^i%3 = y/3^i%3 ∧ y/3^i%3 = z/3^i%3 := by
        exact residues he dx dy dz hm
      rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul (x:=y), Nat.mod_mul (x:=z),
        ih.1, ih.2, next.1, next.2]
      exact ⟨rfl,rfl⟩
  have heq := (step (x+y)).1
  have bound : x+y < 3^(x+y) := Nat.lt_pow_self (by decide : 1 < 3)
  simpa only [Nat.mod_eq_of_lt (by omega : x < 3^(x+y)),
    Nat.mod_eq_of_lt (by omega : y < 3^(x+y))] using heq

theorem ternary_zero_no_square {e k x y z : Nat} (he : 0 < e) (hb : e < 3)
    (hk : 0 < k) (hx : Allowed 3 0 e k x) (hy : Allowed 3 0 e k y)
    (hz : Allowed 3 0 e k z) (hxy : y < x) : x*z ≠ y*y := by
  intro h
  have low : 0 < 3^(k-1) := Nat.pow_pos (by decide)
  obtain ⟨i,u,ex,ux,bx⟩ := normalize (Nat.lt_of_lt_of_le low hx.1) (all_bits hx)
  obtain ⟨j,v,ey,vy,byy⟩ := normalize (Nat.lt_of_lt_of_le low hy.1) (all_bits hy)
  obtain ⟨l,w,ez,wz,bz⟩ := normalize (Nat.lt_of_lt_of_le low hz.1) (all_bits hz)
  have hee : e=1 ∨ e=2 := by omega
  have nz : e*e%3 ≠ 0 := by rcases hee with h | h <;> rw [h] <;> decide
  rw [ex,ey,ez, Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (3^j) v, ← Nat.pow_add,
    ← Nat.pow_add] at h
  have eq := balance (by rw [Nat.mul_mod,ux,wz]; exact nz)
    (by rw [Nat.mul_mod,vy]; exact nz) h
  have same := unit_eq hee ux vy wz bx byy bz eq
  rw [same] at ex
  have lt : j < i := by
    apply Nat.lt_of_not_ge
    intro hle
    have := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0 < 3) hle)
    omega
  have high : 3*y ≤ x := by
    rw [ey, ex, ← Nat.mul_assoc, ← Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt)
  have step : 3*3^(k-1) = 3^k := by
    rw [← Nat.pow_succ', show (k-1).succ = k by omega]
  have lowy := Nat.mul_le_mul_left 3 hy.1
  have hi := hx.2.1
  omega

/-- Complete classification for alphabets in bases at least three. -/
theorem square_classification {b d e : Nat} (hb : 3 ≤ b) (hd : d < e) (he : e < b) :
    (∃ k x y z, 0 < k ∧ Allowed b d e k x ∧ Allowed b d e k y ∧
        Allowed b d e k z ∧ y < x ∧ z < y ∧ x*z = y*y) ↔
      b = 3 ∧ d = 1 ∧ e = 2 := by
  constructor
  · rintro ⟨k,x,y,z,hk,hx,hy,hz,hxy,hyz,eq⟩
    by_cases h4 : 4 ≤ b
    · exact (no_square h4 hd hk hx hy hz hxy hyz eq).elim
    have h3 : b = 3 := by omega
    subst b
    by_cases h0 : d = 0
    · subst d
      exact (ternary_zero_no_square hd he hk hx hy hz hxy eq).elim
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨8,5476,4292,3364,by decide,base_three_example⟩

end DP.Digital
