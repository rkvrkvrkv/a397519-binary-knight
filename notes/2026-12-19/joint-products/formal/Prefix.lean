import Tree
import Row
import Shift

/-!
For fixed top word and factor, fix the sign and a delay s. The first
s left digits agree throughout the fibre. Encode the right digits up
to s, then both streams simultaneously through n, using the omitted
pair at each node. One additional left bit resolves the possible
factor of two in a. The rest of the right stream is handled separately.
-/
namespace DP

namespace Prefix

variable {α : Type} {v : α → Nat → Bool} {s n k a p : Nat}

theorem extend {x y : α} (e : Agree v x y s)
    (tail : Agree (fun z i => v z (s+i)) x y n) : Agree v x y (s+n) := by
  intro i hi
  by_cases h : i < s
  · exact e i h
  · have eq : v x (s + (i-s)) = v y (s + (i-s)) := tail (i-s) (by omega)
    rw [show s + (i-s) = i by omega] at eq
    exact eq

theorem same_left {x y : Nat × Nat} {neg : Bool} (hx : Row k p a x)
    (hy : Row k p a y) (hs : s ≤ k)
    (dx : 4^s ∣ delta p x.1 neg) (dy : 4^s ∣ delta p y.1 neg) :
    Agree (leftBits a) x y s := by
  have eq : x.1 % 4^s = y.1 % 4^s := by
    cases neg with
    | true =>
      apply Shift.mod_cancel_add (z:=p)
      rw [Nat.add_comm x.1, Nat.add_comm y.1]
      exact (Nat.dvd_iff_mod_eq_zero.mp dx).trans (Nat.dvd_iff_mod_eq_zero.mp dy).symm
    | false =>
      exact ((divdiff (Nat.le_of_lt hx.qlt)).mp dx).symm.trans
        ((divdiff (Nat.le_of_lt hy.qlt)).mp dy)
  apply (agree_iff hx.left hy.left hs).mpr
  rw [Nat.mul_comm x.1, Nat.mul_comm y.1]
  exact Shift.mod_congr_mul _ eq

theorem odd_part (ha : a%4 ≠ 0) : ∃ d : Nat, Nat.gcd d 4 = 1 ∧ a ∣ 2*d := by
  suffices q : ∀ t : Nat, t%2=1 → Nat.gcd t 4 = 1 by
    by_cases h : a%2 = 1
    · exact ⟨a, q _ h, Nat.dvd_mul_left a 2⟩
    · refine ⟨a/2, q _ (by omega), ?_⟩
      rw [show 2 * (a/2) = a by omega]
      exact Nat.dvd_refl _
  intro t ht
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases (show t%4=1 ∨ t%4=3 by omega) with h | h <;> rw [h] <;> decide

theorem weaken_one {x y : Nat} (ha : a%4 ≠ 0) (h : x*a%4^(n+1) = y*a%4^(n+1)) :
    x%4^n = y%4^n := by
  obtain ⟨d, hg, hd⟩ := odd_part ha
  have go : ∀ r t, r*a%4^(n+1) = t*a%4^(n+1) → 4^n ∣ d*r - d*t := by
    intro r t e
    have ed : 4^(n+1) ∣ (r-t)*a := by
      rw [Nat.sub_mul]
      exact Shift.mod_sub_dvd e
    have ed' := Nat.dvd_trans ed (Nat.mul_dvd_mul (Nat.dvd_refl (r-t)) hd)
    apply Nat.dvd_of_mul_dvd_mul_left (k:=2) (by decide)
    rw [← Nat.mul_sub, show 2 * (d * (r-t)) = (r-t) * (2*d) by ac_rfl]
    refine Nat.dvd_trans ?_ ed'
    rw [Nat.pow_succ, Nat.mul_comm 2]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (by decide : 2 ∣ 4)
  apply Shift.mod_cancel_mul hg
  rcases Nat.le_total (d*y) (d*x) with hle | hle
  · exact Shift.mod_of_dvd_sub (go x y h) hle
  · exact (Shift.mod_of_dvd_sub (go y x h.symm) hle).symm

theorem resolve {x y : Nat × Nat} (hk : 0 < k) (hx : Row k p a x)
    (hy : Row k p a y) (hn : n ≤ k) (hp : p < 4^n) (e : Agree (leftBits a) x y n)
    (eb : leftBits a x n = leftBits a y n) : x.1 = y.1 := by
  have a4 : a%4 ≠ 0 := by
    have hl := word_low hk hx.top
    intro ha
    rw [Nat.mul_mod, ha] at hl
    simp at hl
  have eq : x.1*a%4^(n+1) = y.1*a%4^(n+1) := by
    by_cases h : n < k
    · apply (agree_iff hx.left hy.left (by omega : n+1 ≤ k)).mp
      intro i hi
      by_cases it : i = n
      · subst i; exact eb
      · exact e i (by omega)
    · have hnk : n = k := by omega
      subst n
      have he := (agree_iff hx.left hy.left (Nat.le_refl k)).mp e
      rw [Nat.mod_eq_of_lt hx.left.1, Nat.mod_eq_of_lt hy.left.1] at he
      rw [he]
  have hw := weaken_one a4 eq
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hx.qlt hp), Nat.mod_eq_of_lt (Nat.lt_trans hy.qlt hp)] at hw
  exact hw

end Prefix

theorem joint_prefix {k p a s n : Nat} {neg : Bool} {S : Nat × Nat → Prop}
    (hk : 0 < k) (hs : s ≤ n) (hn : n ≤ k) (hp : p < 4^n)
    (hS : ∀ z, S z → Row k p a z) (hdiv : ∀ z, S z → 4^s ∣ delta p z.1 neg)
    (joint : ∀ i, i < k → ∀ x, S x → ∃ b d : Bool, ∀ y, S y →
      Agree (leftBits a) x y i → Agree (rightBits p) x y i →
      leftBits a y i = b → rightBits p y i ≠ d) :
    ∃ f : Nat × Nat → Nat, (∀ z, S z → f z < 2^(s+1)*3^(n-s)) ∧
      ∀ x y, S x → S y → f x = f y → x.1 = y.1 ∧ Agree (rightBits p) x y n := by
  obtain ⟨g, gb, gd⟩ := bit_prefix S (rightBits p) s
  have gl : ∀ x y, S x → S y → Agree (leftBits a) x y s :=
    fun x y hx hy => Prefix.same_left (hS x hx) (hS y hy) (by omega) (hdiv x hx) (hdiv y hy)
  let u := fun z i => leftBits a z (s+i)
  let v := fun z i => rightBits p z (s+i)
  let B := fun r z => S z ∧ g z = r
  have enc : ∀ r, ∃ f : Nat × Nat → Nat, (∀ z, B r z → f z < 3^(n-s)) ∧
      ∀ x y, B r x → B r y → f x = f y → Agree u x y (n-s) ∧ Agree v x y (n-s) := by
    intro r
    apply pair_prefix
    intro i hi x hx
    obtain ⟨b, d, hbd⟩ := joint (s+i) (by omega) x hx.1
    refine ⟨b,d,?_⟩
    intro y hy ea eb
    exact hbd y hy.1 (Prefix.extend (gl x y hx.1 hy.1) ea)
      (Prefix.extend (gd x y hx.1 hy.1 (hx.2.trans hy.2.symm)) eb)
  let f := fun r => Classical.choose (enc r)
  have fb : ∀ z, S z → f (g z) z < 3^(n-s) :=
    fun z hz => (Classical.choose_spec (enc (g z))).1 z ⟨hz,rfl⟩
  let tag := fun z => 2^s * (leftBits a z n).toNat + g z
  have tb : ∀ z, S z → tag z < 2^(s+1) := by
    intro z hz
    rw [Nat.pow_succ]
    exact Tree.concat_lt (gb z hz) (Bool.toNat_lt _)
  refine ⟨fun z => 2^(s+1) * f (g z) z + tag z, fun z hz => Tree.concat_lt (tb z hz) (fb z hz), ?_⟩
  intro x y hx hy he
  obtain ⟨et, ef⟩ := Tree.concat_eq (tb x hx) (tb y hy) he
  obtain ⟨eg, eb⟩ := Tree.concat_eq (gb x hx) (gb y hy) et
  have bit : leftBits a x n = leftBits a y n := by
    cases eh : leftBits a x n <;> cases ej : leftBits a y n <;> simp [eh,ej] at eb ⊢
  rw [← eg] at ef
  obtain ⟨eu, ev⟩ := (Classical.choose_spec (enc (g x))).2 x y ⟨hx,rfl⟩ ⟨hy,eg.symm⟩ ef
  have le := Prefix.extend (gl x y hx hy) eu
  have re := Prefix.extend (gd x y hx hy eg) ev
  rw [Nat.add_sub_of_le hs] at le re
  exact ⟨Prefix.resolve hk (hS x hx) (hS y hy) hn hp le bit, re⟩

theorem prefix_size {k s n T : Nat} (hs : s ≤ n) (hn : n+n ≤ k+1)
    (ht : T*T*3^s ≤ 3^(k+1-2*n)*4^s) :
    (2^(s+1)*3^(n-s)*T)*(2^(s+1)*3^(n-s)*T) ≤ 4*3^(k+1) := by
  apply Nat.le_of_mul_le_mul_right (c:=3^s) _ (Nat.pow_pos (by decide))
  calc
    (2^(s+1)*3^(n-s)*T)*(2^(s+1)*3^(n-s)*T)*3^s
        = 4 * 4^s * 3^(n-s+n-s) * (T*T*3^s) := by
          have hs' : n-s+n-s = (n-s)+(n-s) := by omega
          rw [hs', Nat.pow_add 3 (n-s) (n-s), Nat.pow_succ, show 4^s = 2^s * 2^s from Nat.mul_pow 2 2 s,
              show 4 = 2*2 by decide]
          ac_rfl
    _ ≤ 4 * 4^s * 3^(n-s+n-s) * (3^(k+1-2*n)*4^s) := Nat.mul_le_mul_left _ ht
    _ = 4 * 16^s * 3^(k+1-2*s) := by
          rw [show 16^s = 4^s * 4^s from Nat.mul_pow 4 4 s,
              show k+1-2*s = (n-s+n-s)+(k+1-2*n) by omega, Nat.pow_add]
          ac_rfl
    _ ≤ 4 * 27^s * 3^(k+1-2*s) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = 4 * 3^(k+1) * 3^s := by
          rw [show 27^s = 3^(3*s) from (Nat.pow_mul 3 3 s).symm,
              Nat.mul_assoc 4, ← Nat.pow_add, Nat.mul_assoc 4, ← Nat.pow_add,
              show 3*s + (k+1-2*s) = k+1+s by omega]

end DP
