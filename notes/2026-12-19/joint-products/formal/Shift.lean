import Digits
import Ratio

/-!
Digit forcing for two solutions of the same ratio, in base four with
allowed digits 2 and 3. No order assumption on the two solutions is used.
-/

namespace DP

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

theorem mod_cancel_mul {x y p i : Nat} (hp : Nat.gcd p 4 = 1)
    (h : p * x % 4^i = p * y % 4^i) : x % 4^i = y % 4^i := by
  have hg : Nat.gcd (4^i) p = 1 := by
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

/-- Keeping the digit in {2,3} makes each nonempty low prefix at least
half its modulus. This allows digit sums to be compared without a carry bit. -/
theorem half {x k i : Nat} (hx : Word k x) (hi : i < k) :
    4^(i+1) ≤ 2 * (x % 4^(i+1)) := by
  have hl := Nat.mul_le_mul_left (4^i) (hx.2 i hi)
  rw [Nat.pow_succ, Nat.mod_mul]
  omega

theorem low_sum {x y z w k j : Nat}
    (hx : Word k x) (hy : Word k y) (hz : Word k z) (hw : Word k w)
    (hj : j ≤ k) :
    (x + y) % 4^j = (z + w) % 4^j ↔
    x % 4^j + y % 4^j = z % 4^j + w % 4^j := by
  rw [Nat.add_mod x y, Nat.add_mod z w]
  constructor
  · cases j with
    | zero => simp [Nat.mod_one]
    | succ i =>
      have mx := half hx hj
      have my := half hy hj
      have mz := half hz hj
      have mw := half hw hj
      have hp : 0 < 4^(i+1) := Nat.pow_pos (by decide)
      have := Nat.mod_lt x hp
      have := Nat.mod_lt y hp
      have := Nat.mod_lt z hp
      have := Nat.mod_lt w hp
      rw [Nat.mod_eq_sub_mod (a:=x % 4^(i+1) + y % 4^(i+1)) (by omega),
          Nat.mod_eq_sub_mod (a:=z % 4^(i+1) + w % 4^(i+1)) (by omega),
          Nat.mod_eq_of_lt (show x % 4^(i+1) + y % 4^(i+1) - 4^(i+1) < 4^(i+1) by omega),
          Nat.mod_eq_of_lt (show z % 4^(i+1) + w % 4^(i+1) - 4^(i+1) < 4^(i+1) by omega)]
      omega
  · intro h
    rw [h]

theorem sum_digit_iff {x y z w k j : Nat}
    (hx : Word k x) (hy : Word k y) (hz : Word k z) (hw : Word k w)
    (hj : j < k) (lo : (x + y) % 4^j = (z + w) % 4^j) :
    (x + y) % 4^(j+1) = (z + w) % 4^(j+1) ↔
    x / 4^j % 4 + y / 4^j % 4 = z / 4^j % 4 + w / 4^j % 4 := by
  have h := (low_sum hx hy hz hw (by omega : j ≤ k)).mp lo
  rw [low_sum hx hy hz hw hj, Nat.pow_succ]
  simp only [Nat.mod_mul]
  have hp : 0 < 4^j := Nat.pow_pos (by decide)
  constructor
  · intro he
    apply Nat.mul_left_cancel hp
    rw [Nat.mul_add, Nat.mul_add]
    omega
  · intro he
    have := congrArg (4^j * ·) he
    simp only [Nat.mul_add] at this
    omega

theorem nonzero_step {x y i r : Nat} (hr : ¬4 ∣ r)
    (lo : x % 4^i = y % 4^i)
    (dif : x / 4^i % 4 = y / 4^i % 4 + 1)
    (eq : r * x % 4^(i+1) = r * y % 4^(i+1)) : False := by
  have ht : x % 4^(i+1) = 4^i + y % 4^(i+1) := by
    rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul (x:=y), lo, dif, Nat.mul_add, Nat.mul_one]
    omega
  rw [← Nat.mul_mod_mod r x, ← Nat.mul_mod_mod r y, ht, Nat.mul_add] at eq
  have hd := mod_sub_dvd eq
  rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm r] at hd
  exact hr (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) hd)

theorem one_more {k p r x y i : Nat} (hp : Nat.gcd p 4 = 1)
    (hr : ¬4 ∣ r) (hx : Word k (p*x)) (hy : Word k (p*y))
    (hi : i < k) (lo : p*x % 4^i = p*y % 4^i) :
    r*x % 4^(i+1) = r*y % 4^(i+1) ↔ bits (p*x) i = bits (p*y) i := by
  constructor
  · intro eq
    have ne := mod_congr_mul p eq
    rw [Nat.mul_left_comm p r x, Nat.mul_left_comm p r y] at ne
    have h₁ := nonzero_step hr lo (r:=r)
    have h₂ := nonzero_step hr lo.symm (r:=r)
    have d₁ : ¬ (p*x / 4^i % 4 = p*y / 4^i % 4 + 1) := fun h => h₁ h ne
    have d₂ : ¬ (p*y / 4^i % 4 = p*x / 4^i % 4 + 1) := fun h => h₂ h ne.symm
    have := hx.2 i hi
    have := hy.2 i hi
    simp only [bits, decide_eq_decide]
    omega
  · intro eq
    have h : p*x % 4^(i+1) = p*y % 4^(i+1) := by
      rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul (x:=p*y), lo]
      have := hx.2 i hi
      have := hy.2 i hi
      simp only [bits, decide_eq_decide] at eq
      rw [show p*x / 4^i % 4 = p*y / 4^i % 4 by omega]
    exact mod_congr_mul r (mod_cancel_mul hp h)

theorem shifted {k p r s x y i : Nat} (hp : Nat.gcd p 4 = 1)
    (hr : ¬4 ∣ r) (hx : Word k (p*x)) (hy : Word k (p*y))
    (hi : i < k) (lo : p*x % 4^i = p*y % 4^i) :
    (4^s*r*x % 4^(i+s) = 4^s*r*y % 4^(i+s)) ∧
    (4^s*r*x % 4^(i+s+1) = 4^s*r*y % 4^(i+s+1) ↔ bits (p*x) i = bits (p*y) i) := by
  have h : 0 < 4^s := Nat.pow_pos (by decide)
  rw [Nat.mul_assoc (4^s) r x, Nat.mul_assoc (4^s) r y,
      show i + s + 1 = s + (i + 1) by omega, Nat.add_comm i s, Nat.pow_add, Nat.pow_add,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  refine ⟨congrArg (4^s * ·) (mod_congr_mul r (mod_cancel_mul hp lo)), ?_⟩
  rw [← one_more hp hr hx hy hi lo]
  exact ⟨Nat.mul_left_cancel h, congrArg (4^s * ·)⟩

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

/-- 0 and 2 prescribe a unique first digit, while 1 allows both. -/
def colour (neg : Bool) (x y j : Nat) : Nat :=
  if neg then x / 4^j % 4 + y / 4^j % 4 - 4
  else x / 4^j % 4 + 1 - y / 4^j % 4

theorem colour_iff {k p q x y j : Nat} (neg : Bool) (hlt : q < p)
    (hx : Word k (p*x)) (hx' : Word k (q*x)) (hy : Word k (p*y)) (hy' : Word k (q*y))
    (hj : j < k)
    (lo : (if neg then p+q else p-q)*x % 4^j = (if neg then p+q else p-q)*y % 4^j) :
    ((if neg then p+q else p-q)*x % 4^(j+1) = (if neg then p+q else p-q)*y % 4^(j+1)) ↔
    colour neg (p*x) (q*x) j = colour neg (p*y) (q*y) j := by
  have := hx.2 j hj
  have := hx'.2 j hj
  have := hy.2 j hj
  have := hy'.2 j hj
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, if_false, colour] at *
    rw [minus hlt] at lo
    rw [minus hlt, sum_digit_iff hx hy' hy hx' hj lo]
    omega
  | true =>
    simp only [if_true, Nat.add_mul, colour] at *
    rw [sum_digit_iff hx hx' hy hy' hj lo]
    omega

theorem rigid_colour {k x y z w j : Nat} (neg : Bool)
    (hx : Word k x) (hy : Word k y) (hz : Word k z) (hw : Word k w)
    (hj : j < k) (hc : colour neg x y j = colour neg z w j)
    (hf : colour neg x y j ≠ 1) : bits x j = bits z j := by
  have := hx.2 j hj
  have := hy.2 j hj
  have := hz.2 j hj
  have := hw.2 j hj
  simp only [bits, decide_eq_decide]
  cases neg <;> simp only [colour, Bool.false_eq_true, if_true, if_false] at hc hf <;> omega

/-- Under a shared prefix of length i, the bit at i completely determines
the colour at i+s, and the two possible bits yield different colours. -/
theorem first_difference {k p q s x y i : Nat} (neg : Bool) (hp : Nat.gcd p 4 = 1)
    (hs : 4^s ∣ (if neg then p+q else p-q))
    (hs' : ¬4^(s+1) ∣ (if neg then p+q else p-q)) (hlt : q < p)
    (hx : Word k (p*x)) (hx' : Word k (q*x)) (hy : Word k (p*y)) (hy' : Word k (q*y))
    (hi : i+s < k) (lo : p*x % 4^i = p*y % 4^i) :
    colour neg (p*x) (q*x) (i+s) = colour neg (p*y) (q*y) (i+s) ↔
    bits (p*x) i = bits (p*y) i := by
  obtain ⟨r, hr⟩ := hs
  have h : ¬4 ∣ r := by
    intro hd
    apply hs'
    rw [hr, Nat.pow_succ]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) hd
  obtain ⟨hl, he⟩ := shifted (s:=s) hp h hx hy (by omega : i < k) lo
  rw [← hr] at hl he
  exact (colour_iff neg hlt hx hx' hy hy' hi hl).symm.trans he

end Shift

theorem forced {k : Nat} (p q s : Nat) (neg : Bool) (hp : Nat.gcd p 4 = 1)
    (hs : 4^s ∣ (if neg then p+q else p-q))
    (hs' : ¬4^(s+1) ∣ (if neg then p+q else p-q)) (hlt : q < p)
    (S : Nat → Prop) (hS : ∀ c, S c → Word k (p*c) ∧ Word k (q*c)) :
    ∀ i, i+s < k → ∀ x, S x → ∃ b : Bool, ∀ y z, S y → S z →
      Agree (fun c => bits (p*c)) x y i → Agree (fun c => bits (p*c)) x z i →
      bits (p*y) i = b → bits (p*z) i = b → bits (p*y) (i+s) = bits (p*z) (i+s) := by
  intro i hi x _hx
  let col := fun t => Shift.colour neg (p*t) (q*t) (i+s)
  let pre := fun y => Agree (fun c => bits (p*c)) x y i
  have step : ∀ y z, S y → S z → pre y → pre z →
      (col y = col z ↔ bits (p*y) i = bits (p*z) i) := by
    intro y z hy hz hxy hxz
    apply Shift.first_difference neg hp hs hs' hlt
      (hS y hy).1 (hS y hy).2 (hS z hz).1 (hS z hz).2 hi
    apply (agree_iff (hS y hy).1 (hS z hz).1 (by omega : i ≤ k)).mp
    exact fun j hj => (hxy j hj).symm.trans (hxz j hj)
  have choose : ∃ b : Bool, ∀ y, S y → pre y → bits (p*y) i = b → col y ≠ 1 := by
    by_cases h : ∃ z, S z ∧ pre z ∧ col z = 1
    · obtain ⟨z,hz,hxz,hc⟩ := h
      refine ⟨!(bits (p*z) i), ?_⟩
      intro y hy hxy hb hcy
      have eq := (step y z hy hz hxy hxz).mp (hcy.trans hc.symm)
      rw [eq] at hb
      cases h' : bits (p*z) i <;> simp [h'] at hb
    · exact ⟨false, fun y hy hxy _ hc => h ⟨y,hy,hxy,hc⟩⟩
  obtain ⟨b,hb⟩ := choose
  refine ⟨b, ?_⟩
  intro y z hy hz hxy hxz hby hbz
  apply Shift.rigid_colour neg (hS y hy).1 (hS y hy).2 (hS z hz).1 (hS z hz).2 hi
  · exact (step y z hy hz hxy hxz).mpr (hby.trans hbz.symm)
  · exact hb y hy hxy hby

end DP
