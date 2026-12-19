import UDigits

/-!
The base-adic shape of a positive difference for any two-digit alphabet.
Removing the common digit gap first matters when that gap shares a
factor with the base.
-/
namespace DP.Gen

theorem level_of_pos {b D k : Nat} (hd : 0 < D) (hD : D < b^k) :
    ∃ i, i < k ∧ b^i ∣ D ∧ ¬ b^(i+1) ∣ D := by
  exact lt_of_next 0 (Nat.zero_le _) (by simp)
where
  lt_of_next (j : Nat) (hj : j ≤ k) (h : b^j ∣ D) :
      ∃ i, i < k ∧ b^i ∣ D ∧ ¬ b^(i+1) ∣ D := by
    by_cases e : j = k
    · subst j
      exact absurd (Nat.le_of_dvd hd h) (by omega)
    by_cases ne : b^(j+1) ∣ D
    · exact lt_of_next (j+1) (by omega) ne
    · exact ⟨j, by omega, h, ne⟩
  termination_by k-j

private theorem bit_step {b r u : Nat} (hb : 3 ≤ b) (hr : r%b ≠ 0)
    (hu : u%b < 2) (hv : (u+r)%b < 2) :
    r%b=1 ∨ r%b=b-1 := by
  rw [Nat.add_mod] at hv
  have := Nat.mod_lt r (show 0 < b by omega)
  by_cases small : u%b + r%b < b
  · rw [Nat.mod_eq_of_lt small] at hv
    omega
  · omega

/-- Two unequal words differ by the alphabet gap times a power of b
times a factor congruent to either 1 or -1 modulo b. -/
theorem diff_unit {b d e k x y : Nat} (hb : 3 ≤ b) (hd : d < e)
    (hx : Clean b d e k x) (hy : Clean b d e k y) (hxy : y < x) :
    ∃ i r : Nat, i < k ∧ x-y=(e-d)*b^i*r ∧ (r%b=1 ∨ r%b=b-1) ∧ Nat.gcd r b=1 := by
  let X := norm b e k x
  let Y := norm b e k y
  have Hx : x = d * rep b k + (e-d) * X := affine hd hx
  have Hy : y = d * rep b k + (e-d) * Y := affine hd hy
  have hlt : Y < X := Nat.lt_of_mul_lt_mul_left
    (show (e-d) * Y < (e-d) * X by omega)
  have hlt' := Nat.lt_of_le_of_lt (Nat.sub_le X Y) (show X < b^k from norm_lt hb)
  obtain ⟨i,hi,⟨r,hre⟩,hne⟩ := level_of_pos (Nat.sub_pos_of_lt hlt) hlt'
  have hr : r%b ≠ 0 := by
    intro he
    obtain ⟨t,ht⟩ := Nat.dvd_iff_mod_eq_zero.mpr he
    exact hne ⟨t, by rw [hre, ht, Nat.pow_succ, Nat.mul_assoc]⟩
  have eq : X / b^i = Y / b^i + r := by
    rw [show X = Y + b^i*r by omega, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < b))]
  have xl : X / b^i % b < 2 := by unfold X; rw [norm_digit hb hi]; exact Bool.toNat_lt _
  have yl : Y / b^i % b < 2 := by unfold Y; rw [norm_digit hb hi]; exact Bool.toNat_lt _
  rw [eq] at xl
  have sign := bit_step hb hr yl xl
  refine ⟨i,r,hi,?_,sign,?_⟩
  · calc
      _ = (e-d) * (X-Y) := by rw [Nat.mul_sub]; omega
      _ = _ := by rw [hre, Nat.mul_assoc]
  · have hb1 : Nat.gcd (b-1) b = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hh := Nat.dvd_sub (Nat.gcd_dvd_right (b-1) b) (Nat.gcd_dvd_left (b-1) b)
      rwa [show b-(b-1) = 1 by omega] at hh
    rw [Nat.gcd_comm,Nat.gcd_rec]
    rcases sign with hs | hs
    · rw [hs, Nat.gcd_one_left]
    · rw [hs, hb1]

end DP.Gen
