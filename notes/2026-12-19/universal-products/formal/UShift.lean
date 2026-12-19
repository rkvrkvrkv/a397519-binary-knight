import UDigits
import Ratio
import Tree

/-!
Digit forcing for arbitrary bases and pairs of digits.

Pass to the two binary-valued streams encoded in base b. The
offset cancels on subtraction and the digit gap is cancelled as a
positive integer before any modular reduction. This avoids treating
the gap as a unit at composite bases.
-/

namespace DP.Gen

namespace Shift

theorem mod_sub_dvd {x y n : Nat} (h : x % n = y % n) : n ∣ x - y := by
  have H := Nat.mod_add_div x n
  have H' := Nat.mod_add_div y n
  have he : x - y = n * (x / n) - n * (y / n) := by omega
  rw [he, ← Nat.mul_sub]
  exact Nat.dvd_mul_right _ _

theorem mod_of_dvd_sub {x y n : Nat} (h : n ∣ x - y) (hle : y ≤ x) :
    x % n = y % n := by
  obtain ⟨d,hd⟩ := h
  have : x = y + n * d := by omega
  rw [this, Nat.add_mul_mod_self_left]

theorem mod_cancel_add {x y z n : Nat} (h : (x + z) % n = (y + z) % n) :
    x % n = y % n := by
  rcases Nat.le_total y x with h' | h'
  · exact mod_of_dvd_sub (by rw [show x - y = x + z - (y + z) by omega]; exact mod_sub_dvd h) h'
  · exact Eq.symm (mod_of_dvd_sub (by rw [show y - x = y + z - (x + z) by omega]; exact mod_sub_dvd h.symm) h')

theorem mod_congr_add {x y z n : Nat} (h : x % n = y % n) :
    (x + z) % n = (y + z) % n := by
  rw [← Nat.mod_add_mod x, h, Nat.mod_add_mod]

theorem mod_congr_mul {x y n : Nat} (r : Nat) (h : x % n = y % n) :
    r * x % n = r * y % n := by
  rw [← Nat.mul_mod_mod r x, h, Nat.mul_mod_mod]

theorem mod_cancel_mul {x y p i b : Nat} (hp : Nat.gcd p b = 1)
    (h : p * x % b^i = p * y % b^i) : x % b^i = y % b^i := by
  have hg : Nat.gcd (b^i) p = 1 := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_pow_right_of_gcd_eq_one hp
  rcases Nat.le_total y x with h' | h'
  · apply mod_of_dvd_sub _ h'
    apply cancel_coprime_dvd hg
    rw [Nat.mul_sub]
    exact mod_sub_dvd h
  · symm
    apply mod_of_dvd_sub _ h'
    apply cancel_coprime_dvd hg
    rw [Nat.mul_sub]
    exact mod_sub_dvd h.symm

def Small (b k x : Nat) : Prop := ∀ i, i < k → x / b^i % b < 2

/-- Two low prefixes with digits 0 and 1 can be added without
    carrying in every base at least three. -/
theorem sum_lt {b x y k j : Nat} (hb : 3 ≤ b) (hx : Small b k x) (hy : Small b k y)
    (hj : j ≤ k) : x % b^j + y % b^j < b^j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have prev := ih (by omega)
    rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul (x:=y)]
    have l := Nat.mul_le_mul_right (b^i) hb
    rw [Nat.mul_comm b] at l
    have ax := Nat.mul_le_mul_left (b^i) (show x / b^i % b ≤ 1 by have := hx _ hj; omega)
    have ay := Nat.mul_le_mul_left (b^i) (show y / b^i % b ≤ 1 by have := hy _ hj; omega)
    rw [Nat.mul_one] at ax ay
    omega

theorem low_sum {b x y z w k j : Nat} (hb : 3 ≤ b)
    (hx : Small b k x) (hy : Small b k y) (hz : Small b k z) (hw : Small b k w)
    (hj : j ≤ k) :
    (x + y) % b^j = (z + w) % b^j ↔
    x % b^j + y % b^j = z % b^j + w % b^j := by
  rw [Nat.add_mod x y, Nat.add_mod z w,
     Nat.mod_eq_of_lt (sum_lt hb hx hy hj), Nat.mod_eq_of_lt (sum_lt hb hz hw hj)]

theorem sum_digit_iff {b x y z w k j : Nat} (hb : 3 ≤ b)
    (hx : Small b k x) (hy : Small b k y) (hz : Small b k z) (hw : Small b k w)
    (hj : j < k) (lo : (x + y) % b^j = (z + w) % b^j) :
    (x + y) % b^(j+1) = (z + w) % b^(j+1) ↔
    x / b^j % b + y / b^j % b = z / b^j % b + w / b^j % b := by
  have h := (low_sum hb hx hy hz hw (by omega : j ≤ k)).mp lo
  rw [low_sum hb hx hy hz hw hj, Nat.pow_succ]
  simp only [Nat.mod_mul]
  have hp : 0 < b^j := Nat.pow_pos (by omega)
  constructor
  · intro he
    apply Nat.mul_left_cancel hp
    rw [Nat.mul_add, Nat.mul_add]
    omega
  · intro he
    have := congrArg (b^j * ·) he
    simp only [Nat.mul_add] at this
    omega

theorem nonzero_step {b x y i r : Nat} (hb : 3 ≤ b) (hr : ¬b ∣ r)
    (lo : x % b^i = y % b^i)
    (dif : x / b^i % b = y / b^i % b + 1)
    (eq : r * x % b^(i+1) = r * y % b^(i+1)) : False := by
  have ht : x % b^(i+1) = b^i + y % b^(i+1) := by
    rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul (x:=y), lo, dif, Nat.mul_add, Nat.mul_one]
    omega
  rw [← Nat.mul_mod_mod r x, ← Nat.mul_mod_mod r y, ht, Nat.mul_add] at eq
  have hd := mod_sub_dvd eq
  rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm r] at hd
  exact hr (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega)) hd)

theorem one_more {b k r x y i : Nat} (hb : 3 ≤ b)
    (hr : ¬b ∣ r) (hx : Small b k x) (hy : Small b k y)
    (hi : i < k) (lo : x % b^i = y % b^i) :
    r*x % b^(i+1) = r*y % b^(i+1) ↔ x / b^i % b = y / b^i % b := by
  constructor
  · intro eq
    have d₁ : ¬ (x / b^i % b = y / b^i % b + 1) := fun h => nonzero_step hb hr lo h eq
    have d₂ : ¬ (y / b^i % b = x / b^i % b + 1) := fun h => nonzero_step hb hr lo.symm h eq.symm
    have := hx i hi
    have := hy i hi
    omega
  · intro eq
    apply mod_congr_mul
    rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul (x:=y), lo, eq]

theorem shifted {b k r s x y i : Nat} (hb : 3 ≤ b)
    (hr : ¬b ∣ r) (hx : Small b k x) (hy : Small b k y)
    (hi : i < k) (lo : x % b^i = y % b^i) :
    (b^s*r*x % b^(i+s) = b^s*r*y % b^(i+s)) ∧
    (b^s*r*x % b^(i+s+1) = b^s*r*y % b^(i+s+1) ↔ x / b^i % b = y / b^i % b) := by
  have h : 0 < b^s := Nat.pow_pos (by omega)
  rw [Nat.mul_assoc (b^s) r x, Nat.mul_assoc (b^s) r y,
      show i + s + 1 = s + (i + 1) by omega, Nat.add_comm i s, Nat.pow_add, Nat.pow_add,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  refine ⟨congrArg (b^s * ·) (mod_congr_mul r lo), ?_⟩
  rw [← one_more hb hr hx hy hi lo]
  exact ⟨Nat.mul_left_cancel h, congrArg (b^s * ·)⟩

theorem minus {p q x y n : Nat} (hlt : q < p) :
    (p-q)*x % n = (p-q)*y % n ↔ (p*x+q*y) % n = (p*y+q*x) % n := by
  have hx := Nat.mul_le_mul_right x (Nat.le_of_lt hlt)
  have hy := Nat.mul_le_mul_right y (Nat.le_of_lt hlt)
  have h₁ : (p-q)*x + (q*x + q*y) = p*x + q*y := by
    rw [Nat.sub_mul]; omega
  have h₂ : (p-q)*y + (q*x + q*y) = p*y + q*x := by
    rw [Nat.sub_mul]; omega
  rw [← h₁, ← h₂]
  exact ⟨mod_congr_add, mod_cancel_add⟩

theorem minus_stream {b p q x y z w j : Nat} (hp : Nat.gcd p b = 1) (hlt : q < p)
    (rel : p*z + q*y = p*w + q*x) :
    (p-q)*x % b^j = (p-q)*y % b^j ↔ (x+w) % b^j = (y+z) % b^j := by
  rw [minus hlt]
  have hl : p*(x+w) + q*x = (p*x+q*y) + p*z := by rw [Nat.mul_add]; omega
  have hr : p*(y+z) + q*x = (p*y+q*x) + p*z := by rw [Nat.mul_add]; omega
  constructor
  · intro h
    apply mod_cancel_mul hp
    apply mod_cancel_add (z := q*x)
    rw [hl,hr]
    exact mod_congr_add h
  · intro h
    apply mod_cancel_add (z := p*z)
    rw [← hl,← hr]
    exact mod_congr_add (mod_congr_mul _ h)

theorem plus_stream {b p q x y z w j : Nat} (hp : Nat.gcd p b = 1)
    (rel : p*z + q*y = p*w + q*x) :
    (p+q)*x % b^j = (p+q)*y % b^j ↔ (x+z) % b^j = (y+w) % b^j := by
  have hl : p*(x+z) + q*y = (p+q)*x + p*w := by rw [Nat.mul_add,Nat.add_mul]; omega
  have hr : p*(y+w) + q*y = (p+q)*y + p*w := by rw [Nat.mul_add,Nat.add_mul]; omega
  constructor
  · intro h
    apply mod_cancel_mul hp
    apply mod_cancel_add (z := q*y)
    rw [hl,hr]
    exact mod_congr_add h
  · intro h
    apply mod_cancel_add (z := p*w)
    rw [← hl,← hr]
    exact mod_congr_add (mod_congr_mul _ h)

/-- Of the three colours 0,1,2, only 1 permits either first digit. -/
def colour (b : Nat) (neg : Bool) (x y j : Nat) : Nat :=
  if neg then x / b^j % b + y / b^j % b
  else x / b^j % b + 1 - y / b^j % b

theorem colour_iff {b k p q x y z w j : Nat} (neg : Bool)
    (hb : 3 ≤ b) (hp : Nat.gcd p b = 1) (hlt : q < p)
    (hx : Small b k x) (hz : Small b k z) (hy : Small b k y) (hw : Small b k w)
    (rel : p*z + q*y = p*w + q*x) (hj : j < k)
    (lo : (if neg then p+q else p-q)*x % b^j = (if neg then p+q else p-q)*y % b^j) :
    ((if neg then p+q else p-q)*x % b^(j+1) = (if neg then p+q else p-q)*y % b^(j+1)) ↔
    colour b neg x z j = colour b neg y w j := by
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, if_false, colour] at *
    rw [minus_stream hp hlt rel] at lo
    rw [minus_stream hp hlt rel, sum_digit_iff hb hx hw hy hz hj lo]
    have := hw j hj
    have := hz j hj
    omega
  | true =>
    simp only [if_true, colour] at *
    rw [plus_stream hp rel] at lo
    rw [plus_stream hp rel, sum_digit_iff hb hx hz hy hw hj lo]

theorem rigid_colour {b k x y z w j : Nat} (neg : Bool)
    (hx : Small b k x) (hy : Small b k y) (hz : Small b k z) (hw : Small b k w)
    (hj : j < k) (hc : colour b neg x y j = colour b neg z w j)
    (hf : colour b neg x y j ≠ 1) : x / b^j % b = z / b^j % b := by
  have := hx j hj
  have := hy j hj
  have := hz j hj
  have := hw j hj
  cases neg <;> simp only [colour, Bool.false_eq_true, if_true, if_false] at hc hf <;> omega

/-- Under a shared prefix of length i, the bit at i completely determines
    the colour at i+s, and the two possible bits yield different colours. -/
theorem first_difference {b k p q s x y z w i : Nat} (neg : Bool)
    (hb : 3 ≤ b) (hp : Nat.gcd p b = 1)
    (hs : b^s ∣ (if neg then p+q else p-q))
    (hs' : ¬b^(s+1) ∣ (if neg then p+q else p-q)) (hlt : q < p)
    (hx : Small b k x) (hz : Small b k z) (hy : Small b k y) (hw : Small b k w)
    (rel : p*z + q*y = p*w + q*x)
    (hi : i+s < k) (lo : x % b^i = y % b^i) :
    colour b neg x z (i+s) = colour b neg y w (i+s) ↔
    x / b^i % b = y / b^i % b := by
  obtain ⟨r, hr⟩ := hs
  have h : ¬b ∣ r := by
    intro hd
    apply hs'
    rw [hr, Nat.pow_succ]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) hd
  obtain ⟨hl, he⟩ := shifted (s:=s) hb h hx hy (by omega : i < k) lo
  rw [← hr] at hl he
  exact (colour_iff neg hb hp hlt hx hz hy hw rel hi hl).symm.trans he

theorem norm_small {b k e x : Nat} (hb : 3 ≤ b) : Small b k (norm b e k x) := by
  intro i hi
  rw [norm_digit hb hi]
  exact Bool.toNat_lt _

theorem norm_digit_iff {b k e x y i : Nat} (hb : 3 ≤ b) (hi : i < k) :
    norm b e k x / b^i % b = norm b e k y / b^i % b ↔ bits b e x i = bits b e y i := by
  rw [norm_digit hb hi, norm_digit hb hi]
  cases bits b e x i <;> cases bits b e y i <;> decide

theorem norm_relation {b d e k p q x y : Nat} (hd : d < e)
    (hx : Clean b d e k (p*x)) (hx' : Clean b d e k (q*x))
    (hy : Clean b d e k (p*y)) (hy' : Clean b d e k (q*y)) :
    p * norm b e k (q*x) + q * norm b e k (p*y) =
    p * norm b e k (q*y) + q * norm b e k (p*x) := by
  have rel : p*(q*x) + q*(p*y) = p*(q*y) + q*(p*x) := by
    rw [Nat.mul_left_comm q p y, Nat.mul_left_comm q p x, Nat.add_comm]
  rw [affine hd hx, affine hd hx', affine hd hy, affine hd hy'] at rel
  simp only [Nat.mul_add] at rel
  apply Nat.mul_left_cancel (show 0 < e-d by omega)
  rw [Nat.mul_add, Nat.mul_add (e-d) (p * norm b e k (q*y))]
  simp only [Nat.mul_left_comm (e-d) p, Nat.mul_left_comm (e-d) q]
  omega

end Shift

theorem forced {b d e k : Nat} (hb : 3 ≤ b) (hd : d < e)
    (p q s : Nat) (neg : Bool) (hp : Nat.gcd p b = 1)
    (hs : b^s ∣ (if neg then p+q else p-q))
    (hs' : ¬b^(s+1) ∣ (if neg then p+q else p-q)) (hlt : q < p)
    (S : Nat → Prop) (hS : ∀ c, S c → Clean b d e k (p*c) ∧ Clean b d e k (q*c)) :
    ∀ i, i+s < k → ∀ x, S x → ∃ t : Bool, ∀ y z, S y → S z →
      Agree (fun c => bits b e (p*c)) x y i → Agree (fun c => bits b e (p*c)) x z i →
      bits b e (p*y) i = t → bits b e (p*z) i = t →
      bits b e (p*y) (i+s) = bits b e (p*z) (i+s) := by
  intro i hi x _hx
  let col := fun t => Shift.colour b neg (norm b e k (p*t)) (norm b e k (q*t)) (i+s)
  let pre := fun y => Agree (fun c => bits b e (p*c)) x y i
  have step : ∀ y z, S y → S z → pre y → pre z →
      (col y = col z ↔ bits b e (p*y) i = bits b e (p*z) i) := by
    intro y z hy hz hxy hxz
    rw [← Shift.norm_digit_iff (k:=k) hb (by omega : i < k)]
    apply Shift.first_difference neg hb hp hs hs' hlt
      (Shift.norm_small hb) (Shift.norm_small hb) (Shift.norm_small hb) (Shift.norm_small hb)
      (Shift.norm_relation hd (hS y hy).1 (hS y hy).2 (hS z hz).1 (hS z hz).2) hi
    apply (norm_agree hb (by omega : i ≤ k)).mp
    exact fun j hj => (hxy j hj).symm.trans (hxz j hj)
  have choose : ∃ t : Bool, ∀ y, S y → pre y → bits b e (p*y) i = t → col y ≠ 1 := by
    by_cases h : ∃ z, S z ∧ pre z ∧ col z = 1
    · obtain ⟨z,hz,hxz,hc⟩ := h
      refine ⟨!(bits b e (p*z) i), ?_⟩
      intro y hy hxy ht hcy
      have eq := (step y z hy hz hxy hxz).mp (hcy.trans hc.symm)
      rw [eq] at ht
      cases h' : bits b e (p*z) i <;> simp [h'] at ht
    · exact ⟨false, fun y hy hxy _ hc => h ⟨y,hy,hxy,hc⟩⟩
  obtain ⟨t,ht⟩ := choose
  refine ⟨t, ?_⟩
  intro y z hy hz hxy hxz hby hbz
  apply (Shift.norm_digit_iff hb hi).mp
  exact Shift.rigid_colour neg (Shift.norm_small hb) (Shift.norm_small hb)
    (Shift.norm_small hb) (Shift.norm_small hb) hi
    ((step y z hy hz hxy hxz).mpr (hby.trans hbz.symm)) (ht y hy hxy hby)

end DP.Gen
