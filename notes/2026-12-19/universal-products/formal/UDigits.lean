import UBase

namespace DP.Gen

/-- Prefix of the binary choices, with the original place weights. -/
def norm (b e : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => norm b e k x + b^k * (bits b e x k).toNat

def rep (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => rep b k + b^k

theorem affine {b d e k x : Nat} (hd : d < e) (hx : Clean b d e k x) :
    x = d * rep b k + (e-d) * norm b e k x := by
  have aux : ∀ i, i ≤ k → x % b^i = d * rep b i + (e-d) * norm b e i x := by
    intro i
    induction i with
    | zero => simp [norm,rep,Nat.mod_one]
    | succ i ih =>
      intro hi
      have digit : x / b^i % b = d + (e-d) * (bits b e x i).toNat := by
        rcases hx.1.2 i hi with h|h
        · simp [bits,h,Nat.ne_of_lt hd]
        · simp [bits,h,Nat.add_sub_of_le (Nat.le_of_lt hd)]
      rw [Nat.pow_succ,Nat.mod_mul,ih (by omega),digit,rep,norm,
        Nat.mul_add, Nat.mul_add d, Nat.mul_add (e-d), Nat.mul_comm d (b^i),
        Nat.mul_left_comm (e-d) (b^i)]
      omega
  simpa only [Nat.mod_eq_of_lt hx.1.1] using aux k (Nat.le_refl k)

theorem norm_lt {b e k x : Nat} (hb : 3 ≤ b) : norm b e k x < b^k := by
  induction k with
  | zero => simp [norm]
  | succ i ih =>
    rw [norm, Nat.pow_succ]
    have := Nat.mul_le_mul_left (b^i) (by omega : 2 ≤ b)
    cases bits b e x i <;> simp <;> omega

theorem norm_mod {b e k x i : Nat} (hb : 3 ≤ b) (hi : i ≤ k) :
    norm b e k x % b^i = norm b e i x := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [norm]
  | succ k ih =>
    by_cases h : i=k+1
    · subst i; exact Nat.mod_eq_of_lt (norm_lt hb)
    · rw [norm, Nat.add_mod, Nat.mod_eq_zero_of_dvd
         (Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : i ≤ k)) (Nat.dvd_mul_right _ _)),
         Nat.add_zero, Nat.mod_mod]
      exact ih (by omega)

theorem norm_digit {b e k x i : Nat} (hb : 3 ≤ b) (hi : i < k) :
    norm b e k x / b^i % b = (bits b e x i).toNat := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.pow_succ, norm_mod hb hi, norm,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < b)),
      Nat.div_eq_of_lt (norm_lt hb), Nat.zero_add]

theorem norm_agree {b e k x y i : Nat} (hb : 3 ≤ b) (hi : i ≤ k) :
    Agree (bits b e) x y i ↔ norm b e k x % b^i = norm b e k y % b^i := by
  constructor
  · rw [norm_mod hb hi, norm_mod hb hi]
    induction i with
    | zero => simp [norm]
    | succ i ih =>
      intro h
      simp only [norm, ih (by omega) (fun j hj => h j (by omega)), h i (by omega)]
  · intro h j hj
    have eq := congrArg (· % b^(j+1)) h
    dsimp only at eq
    have dvd := Nat.pow_dvd_pow b (show j+1 ≤ i by omega)
    rw [Nat.mod_mod_of_dvd _ dvd, Nat.mod_mod_of_dvd _ dvd, Nat.pow_succ] at eq
    have hp : (bits b e x j).toNat = (bits b e y j).toNat := by
      rw [← norm_digit (k:=k) hb (by omega : j<k), ← norm_digit (k:=k) (x:=y) hb (by omega : j<k),
          ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (norm b e k y), eq]
    cases ha : bits b e x j <;> cases hc : bits b e y j <;> simp_all

theorem agree_iff {b d e k x y i : Nat} (hx : Clean b d e k x) (hy : Clean b d e k y)
    (hi : i ≤ k) : Agree (bits b e) x y i ↔ x % b^i = y % b^i := by
  constructor
  · induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      intro h
      have hlo := ih (by omega) (fun j hj => h j (by omega))
      have ht := h i (by omega)
      have hd : x / b^i % b = y / b^i % b := by
        have := hx.1.2 i hi
        have hy' := hy.1.2 i hi
        simp only [bits, decide_eq_decide] at ht
        omega
      rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul (x:=y), hlo, hd]
  · intro h j hj
    have eq := congrArg (· % b^(j+1)) h
    dsimp only at eq
    have dvd := Nat.pow_dvd_pow b (show j+1 ≤ i by omega)
    rw [Nat.mod_mod_of_dvd _ dvd, Nat.mod_mod_of_dvd _ dvd, Nat.pow_succ] at eq
    unfold bits
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, eq]

end DP.Gen
