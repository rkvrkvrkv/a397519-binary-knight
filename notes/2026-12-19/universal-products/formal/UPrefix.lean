import UOffset
import Tree

/-!
Cost of the prefix for fixed X, p, sign and exact delay s.
Shift *both* streams by the common offset h. The first s positions have
only a right choice. The remaining n-s positions have at most 3 choices.
After passing the end of a word the omitted pair is automatic.
-/
namespace DP.Gen

namespace Prefix
variable {α : Type} {v : α → Nat → Bool} {s n k a p b d e : Nat}

theorem extend {x y : α} (e : Agree v x y s)
    (tail : Agree (fun z i => v z (s+i)) x y n) : Agree v x y (s+n) := by
  intro i hi
  by_cases h : i < s
  · exact e i h
  · have eq : v x (s + (i-s)) = v y (s + (i-s)) := tail (i-s) (by omega)
    rw [show s + (i-s) = i by omega] at eq
    exact eq

theorem same_residue {x y : Nat × Nat} {neg : Bool} (hx : Row b d e k p a x)
    (hy : Row b d e k p a y)
    (dx : b^s ∣ delta p x.1 neg) (dy : b^s ∣ delta p y.1 neg) :
    x.1 % b^s = y.1 % b^s := by
  cases neg with
  | true =>
    apply Corner.mod_cancel_add (z:=p)
    rw [Nat.add_comm x.1, Nat.add_comm y.1]
    exact (Nat.dvd_iff_mod_eq_zero.mp dx).trans (Nat.dvd_iff_mod_eq_zero.mp dy).symm
  | false =>
    exact (Corner.mod_of_dvd_sub dx (Nat.le_of_lt hx.qlt)).symm.trans
      (Corner.mod_of_dvd_sub dy (Nat.le_of_lt hy.qlt))

end Prefix

theorem joint_prefix {b d e k p a s n : Nat} {neg : Bool} {S : Nat × Nat → Prop}
    (hb : 3 ≤ b) (hd : d < e) (he : e < b) (hs : 0 < s) (hsn : s ≤ n) (hp : p < b^n)
    (hS : ∀ z, S z → Row b d e k p a z) (hdiv : ∀ z, S z → b^s ∣ delta p z.1 neg) :
    ∃ f : Nat × Nat → Nat, (∀ z, S z → f z < 2^s*3^(n-s)) ∧
      ∀ x y, S x → S y → f x = f y → x.1 = y.1 ∧ Agree (rightBits b e p) x y n := by
  by_cases nonempty : ∃ z, S z
  case neg =>
    exact ⟨fun _ => 0, fun z hz => (nonempty ⟨z,hz⟩).elim, fun z _ hz => (nonempty ⟨z,hz⟩).elim⟩
  obtain ⟨z,hz⟩ := nonempty
  obtain ⟨h,hh⟩ := Offset.exists_least hb hd (hS z hz)
  have residue := fun x y hx hy =>
    Prefix.same_residue (hS x hx) (hS y hy) (hdiv x hx) (hdiv y hy)
  have hq : ∀ x y, S x → S y → x.1%b=y.1%b := by
    intro x y hx hy
    have H := congrArg (· % b) (residue x y hx hy)
    dsimp only at H
    have dvd : b ∣ b^s := by simpa using Nat.pow_dvd_pow b (show 1 ≤ s by omega)
    rwa [Nat.mod_mod_of_dvd _ dvd,Nat.mod_mod_of_dvd _ dvd] at H
  have joint := joint_short hb hd hS hq
  have gl : ∀ x y, S x → S y → Agree (leftBits b e a) x y (h+s) :=
    fun x y hx hy => Offset.left hb hd he hh (hS x hx) (hS y hy) (residue x y hx hy)
  have gr : ∀ x y, S x → S y → Agree (rightBits b e p) x y h := by
    intro x y hx hy i hi
    exact ((Offset.right_top hb hd hh (hS x hx)) i hi).symm.trans
      (Offset.right_top hb hd hh (hS y hy) i hi)
  obtain ⟨g, gb, gd⟩ := bit_prefix S (fun z i => rightBits b e p z (h+i)) s
  have gr' : ∀ x y, S x → S y → g x = g y → Agree (rightBits b e p) x y (h+s) :=
    fun x y hx hy eq => Prefix.extend (gr x y hx hy) (gd _ _ hx hy eq)
  let u := fun z i => leftBits b e a z (h+s+i)
  let v := fun z i => rightBits b e p z (h+s+i)
  let B := fun r z => S z ∧ g z = r
  have enc : ∀ r, ∃ f : Nat × Nat → Nat, (∀ z, B r z → f z < 3^(n-s)) ∧
      ∀ x y, B r x → B r y → f x = f y → Agree u x y (n-s) ∧ Agree v x y (n-s) := by
    intro r
    apply pair_prefix
    intro i _ x hx
    by_cases valid : h+s+i < k
    · obtain ⟨t, w, htw⟩ := joint (h+s+i) valid x hx.1
      refine ⟨t,w,?_⟩
      intro y hy ea eb
      exact htw y hy.1 (Prefix.extend (gl x y hx.1 hy.1) ea)
        (Prefix.extend (gr' x y hx.1 hy.1 (hx.2.trans hy.2.symm)) eb)
    · refine ⟨true,true,?_⟩
      intro y hy _ _ hybit
      have lt : y.1*a < b^(h+s+i) := Nat.lt_of_lt_of_le (hS y hy.1).left.1.1
        (Nat.pow_le_pow_right (by omega) (by omega))
      have ep : 0 ≠ e := by omega
      simp only [u,leftBits,bits,Nat.div_eq_of_lt lt,Nat.zero_mod,decide_eq_true_eq] at hybit
      exact (ep hybit).elim
  let f := fun r => Classical.choose (enc r)
  have fb : ∀ z, S z → f (g z) z < 3^(n-s) :=
    fun z hz => (Classical.choose_spec (enc (g z))).1 z ⟨hz,rfl⟩
  refine ⟨fun z => 2^s * f (g z) z + g z, fun z hz => Tree.concat_lt (gb z hz) (fb z hz), ?_⟩
  intro x y hx hy eq
  obtain ⟨eg,ef⟩ := Tree.concat_eq (gb x hx) (gb y hy) eq
  rw [← eg] at ef
  obtain ⟨eu, ev⟩ := (Classical.choose_spec (enc (g x))).2 x y ⟨hx,rfl⟩ ⟨hy,eg.symm⟩ ef
  have le := Prefix.extend (gl x y hx hy) eu
  have re := Prefix.extend (gr' x y hx hy eg) ev
  rw [show h+s+(n-s)=h+n by omega] at le re
  exact ⟨Offset.resolve hb hd hh (hS x hx) (hS y hy) hp le, fun i hi => re i (by omega)⟩

theorem prefix_size {k s n T : Nat} (hs : s ≤ n) (hn : n+n ≤ k+1)
    (ht : T*T*3^s ≤ 3^(k+1-2*n)*4^s) :
    (2^s*3^(n-s)*T)*(2^s*3^(n-s)*T)*27^s ≤ 3^(k+1)*16^s := by
  calc
    _ = 4^s * 3^(n+n) * (T*T*3^s) := by
      rw [show 27^s = 3^s * 3^s * 3^s by rw [← Nat.mul_pow, ← Nat.mul_pow],
        show 4^s = 2^s * 2^s from Nat.mul_pow 2 2 s,
        show 3^(n+n) = 3^(n-s)*3^s*(3^(n-s)*3^s) by
          rw [← Nat.pow_add, Nat.sub_add_cancel hs, ← Nat.pow_add]]
      ac_rfl
    _ ≤ 4^s * 3^(n+n) * (3^(k+1-2*n)*4^s) := Nat.mul_le_mul_left _ ht
    _ = _ := by
      rw [show 16^s = 4^s * 4^s from Nat.mul_pow 4 4 s,
          show 3^(k+1) = 3^(n+n)*3^(k+1-2*n) by
            rw [← Nat.pow_add,show n+n+(k+1-2*n)=k+1 by omega]]
      ac_rfl

end DP.Gen
