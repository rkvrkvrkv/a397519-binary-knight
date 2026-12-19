import Base

/-!
Digit sets in bases at least four contain no nonconstant
three-term geometric progression of a fixed digit length.

The argument only uses integer inequalities. At the highest digit
where three ordered words separate, one adjacent gap fits in a
single child and the other crosses the gap between the children.
Their ratio exceeds b−2. For a geometric progression its larger
ratio would be strictly below √b.
-/

namespace DP.Digital

/-- Positive k-digit words over precisely the allowed alphabet.
The lower size bound disallows a leading zero when d = 0. -/
def Allowed (b d e k x : Nat) : Prop :=
  b^(k-1) ≤ x ∧ x < b^k ∧ ∀ i, i < k → x / b^i % b = d ∨ x / b^i % b = e

private def span (b d e : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => span b d e i + b^i*(e-d)

private theorem span_id {b : Nat} (hb : 4 ≤ b) (d e i : Nat) :
    b^i*(e-d) = (b-2)*span b d e i + span b d e i + (e-d) := by
  induction i with
  | zero => simp [span, Nat.mod_one]
  | succ i ih =>
    rw [span, Nat.pow_succ', Nat.mul_assoc, Nat.mul_add (b-2)]
    have step : b * (b^i * (e-d)) =
        (b-2) * (b^i * (e-d)) + 2 * (b^i * (e-d)) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ b)]
    omega

private theorem close {b d e k x y i : Nat}
    (hx : Allowed b d e k x) (hy : Allowed b d e k y) (hd : d < e) (hi : i ≤ k) :
    x % b^i ≤ y % b^i + span b d e i := by
  induction i with
  | zero => simp [span, Nat.mod_one]
  | succ i ih =>
    have prev := ih (by omega)
    rw [span, Nat.pow_succ, Nat.mod_mul, Nat.mod_mul (x:=y)]
    have a := hx.2.2 i hi
    have c := hy.2.2 i hi
    have h : b^i * (x / b^i % b) ≤ b^i * (y / b^i % b) + b^i*(e-d) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

private theorem gap_case {b d e k x y i : Nat}
    (hb : 4 ≤ b) (hd : d < e) (hx : Allowed b d e k x)
    (hy : Allowed b d e k y) (hxy : y < x) (hi : i < k)
    (pre : x / b^(i+1) = y / b^(i+1)) :
    (x / b^i = y / b^i ∧ x-y ≤ span b d e i) ∨
    (x / b^i % b = e ∧ y / b^i % b = d ∧ (b-2)*span b d e i < x-y) := by
  have xx := Nat.mod_add_div x (b^i)
  have yy := Nat.mod_add_div y (b^i)
  by_cases eq : x / b^i = y / b^i
  · have h := close hx hy hd (Nat.le_of_lt hi)
    rw [eq] at xx
    exact .inl ⟨eq,by omega⟩
  have short := close hy hx hd (Nat.le_of_lt hi)
  have lt : y / b^i ≤ x / b^i := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr
    (Nat.le_trans (Nat.div_mul_le_self y _) (Nat.le_of_lt hxy))
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at pre
  have dx := Nat.mod_add_div (x / b^i) b
  have dy := Nat.mod_add_div (y / b^i) b
  rw [pre] at dx
  have xd := hx.2.2 i hi
  have yd := hy.2.2 i hi
  have xh : x / b^i % b = e := by omega
  have yl : y / b^i % b = d := by omega
  have jump : x / b^i = y / b^i + (e-d) := by omega
  rw [jump, Nat.mul_add] at xx
  have sp := span_id hb d e i
  exact .inr ⟨xh,yl,by omega⟩


/-- The gap separation holds without a geometric-progression assumption. -/
theorem gap_separation {b d e k x y z : Nat}
    (hb : 4 ≤ b) (hd : d < e)
    (hx : Allowed b d e k x) (hy : Allowed b d e k y) (hz : Allowed b d e k z)
    (hxy : y < x) (hyz : z < y) :
    (b-2)*(x-y) < y-z ∨ (b-2)*(y-z) < x-y := by
  suffices hh : ∀ i, i ≤ k → x / b^i = y / b^i → y / b^i = z / b^i →
      (b-2)*(x-y) < y-z ∨ (b-2)*(y-z) < x-y by
    exact hh k (Nat.le_refl _) ((Nat.div_eq_of_lt hx.2.1).trans
      (Nat.div_eq_of_lt hy.2.1).symm)
      ((Nat.div_eq_of_lt hy.2.1).trans (Nat.div_eq_of_lt hz.2.1).symm)
  intro i
  induction i with
  | zero =>
    intro _ h _
    simp only [Nat.pow_zero, Nat.div_one] at h
    exact (Nat.ne_of_lt hxy h.symm).elim
  | succ i ih =>
    intro hi ex ey
    rcases gap_case hb hd hx hy hxy hi ex with ⟨eqX,cX⟩ | ⟨_,ly,fX⟩ <;>
      rcases gap_case hb hd hy hz hyz hi ey with ⟨eqY,cY⟩ | ⟨uy,_,fY⟩
    · exact ih (by omega) eqX eqY
    · exact .inl (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ cX) fY)
    · exact .inr (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ cY) fX)
    · exact (Nat.ne_of_lt hd (ly.symm.trans uy)).elim

/-- At fixed digit length, distinct words in a two-digit alphabet
in any base b ≥ 4 never form a three-term geometric progression. -/
theorem no_square {b d e k x y z : Nat}
    (hb : 4 ≤ b) (hd : d < e) (hk : 0 < k)
    (hx : Allowed b d e k x) (hy : Allowed b d e k y) (hz : Allowed b d e k z)
    (hxy : y < x) (hyz : z < y) : x*z ≠ y*y := by
  intro prod
  have eq : (x-y)*z = (y-z)*y := by
    rw [Nat.sub_mul, Nat.sub_mul, prod, Nat.mul_comm z y]
  have up : y-z < x-y := by
    apply Nat.lt_of_mul_lt_mul_right (a:=z)
    rw [eq]
    exact Nat.mul_lt_mul_of_pos_left hyz (by omega)
  have vs : x < b*z := by
    have e : b * b^(k-1) = b^k := by
      rw [← Nat.pow_succ', show (k-1).succ = k by omega]
    exact Nat.lt_of_lt_of_le hx.2.1 (by rw [← e]; exact Nat.mul_le_mul_left b hz.1)
  have upper : y < (b-2)*z := by
    apply Nat.lt_of_not_ge
    intro neg
    have bound : b ≤ (b-2)*(b-2) := by
      have h := Nat.mul_le_mul_left (b-2) (by omega : 2 ≤ b-2)
      omega
    have pos : 0 < z := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hz.1
    have bad : y*y < y*y := calc
      y*y = x*z := prod.symm
      _ < b*z*z := Nat.mul_lt_mul_of_pos_right vs pos
      _ ≤ (b-2)*(b-2)*z*z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bound)
      _ = ((b-2)*z)*((b-2)*z) := by ac_rfl
      _ ≤ y*y := Nat.mul_le_mul neg neg
    exact Nat.lt_irrefl _ bad
  rcases gap_separation hb hd hx hy hz hxy hyz with hm | hm
  · have hh := Nat.le_mul_of_pos_left (x-y) (show 0 < b-2 by omega)
    omega
  · have hl := Nat.mul_lt_mul_of_pos_left upper (Nat.sub_pos_of_lt hyz)
    rw [← eq, ← Nat.mul_assoc, Nat.mul_comm (y-z) (b-2)] at hl
    exact Nat.not_lt_of_ge (Nat.le_of_lt hm) (Nat.lt_of_mul_lt_mul_right hl)

/-- Bridge to the concrete alphabet used in the rest of the project. -/
theorem allowed_iff_word {k x : Nat} (hk : 0 < k) :
    Allowed 4 2 3 k x ↔ Word k x := by
  constructor
  · intro hx
    refine ⟨hx.2.1, fun i hi => ?_⟩
    have := hx.2.2 i hi
    omega
  · intro hx
    refine ⟨?_,hx.1,fun i hi => ?_⟩
    · have h := hx.2 (k-1) (by omega)
      have m := Nat.mod_le (x / 4^(k-1)) 4
      have hh : 1 ≤ x / 4^(k-1) := by omega
      simpa only [Nat.one_mul] using
        (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 4))).mp hh
    · have hl := hx.2 i hi
      have hu := Nat.mod_lt (x / 4^i) (by decide : 0 < 4)
      omega

theorem word_no_square {k x y z : Nat} (hk : 0 < k)
    (hx : Word k x) (hy : Word k y) (hz : Word k z)
    (hxy : y < x) (hyz : z < y) : x*z ≠ y*y :=
  no_square (b:=4) (d:=2) (e:=3) (by decide) (by decide) hk
    ((allowed_iff_word hk).mpr hx) ((allowed_iff_word hk).mpr hy)
    ((allowed_iff_word hk).mpr hz) hxy hyz

/-- The uniform result fails at b = 3. -/
theorem base_three_example :
    Allowed 3 1 2 8 5476 ∧ Allowed 3 1 2 8 4292 ∧ Allowed 3 1 2 8 3364 ∧
    4292 < 5476 ∧ 3364 < 4292 ∧ 5476*3364 = 4292*4292 := by
  simp [Allowed, Nat.forall_lt_succ_right]

end DP.Digital
