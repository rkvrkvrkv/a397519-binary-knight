import Ratio
import UBase
import UDigits

/-!
A missing corner for the joint prefix tree in an arbitrary base.
After cancelling the common digit gap from an exact integer identity,
the new bottom digit is affine in the two new digits modulo b. Its
two coefficients are units, even if the digit gap itself is not.
-/

namespace DP.Gen
namespace Corner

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

/-- The paired lower prefixes of the upper entries determine the
lower prefix of the bottom entry. -/
theorem bottom_prefix {A B C U V W U' V' W' i b : Nat} (hA : Nat.gcd A b = 1)
    (hu : U % b^i = U' % b^i) (hv : V % b^i = V' % b^i)
    (h : A*W+B*V'+C*U' = A*W'+B*V+C*U) :
    W % b^i = W' % b^i := by
  have hm := congrArg (· % b^i) h
  dsimp only at hm
  rw [← Nat.add_mod_mod _ (C*U), mod_congr_mul C hu, Nat.add_mod_mod] at hm
  have hn := mod_cancel_add hm
  rw [← Nat.add_mod_mod _ (B*V), mod_congr_mul B hv, Nat.add_mod_mod] at hn
  exact mod_cancel_mul hA (mod_cancel_add hn)

/-- Division by the prefix base preserves the identity when all three
pairs of prefixes agree. No unknown carry remains. -/
theorem div_identity {A B C U V W U' V' W' m : Nat} (hm : 0 < m)
    (hu : U%m = U'%m) (hv : V%m = V'%m) (hw : W%m = W'%m)
    (h : A*W+B*V'+C*U' = A*W'+B*V+C*U) :
    A*(W/m)+B*(V'/m)+C*(U'/m) = A*(W'/m)+B*(V/m)+C*(U/m) := by
  have split (x y z : Nat) :
      A*x+B*y+C*z = (A*(x%m)+B*(y%m)+C*(z%m)) + m*(A*(x/m)+B*(y/m)+C*(z/m)) := by
    calc
      _ = A*(x%m+m*(x/m)) + B*(y%m+m*(y/m)) + C*(z%m+m*(z/m)) := by
        rw [Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div]
      _ = _ := by simp only [Nat.mul_add]; ac_rfl
  rw [split W V' U', split W' V U, hu, hv, hw] at h
  exact Nat.mul_left_cancel hm (Nat.add_left_cancel h)

private theorem digits_mod (b A B C X Y Z : Nat) :
    (A*X+B*Y+C*Z)%b = (A%b*(X%b)+B%b*(Y%b)+C%b*(Z%b))%b := by
  rw [Nat.add_mod, Nat.add_mod (A*X), Nat.mul_mod, Nat.mul_mod B, Nat.mul_mod C,
    ← Nat.add_mod (A%b*(X%b)) (B%b*(Y%b)), ← Nat.add_mod]

theorem unit_mul {x y b : Nat} (hx : Nat.gcd x b = 1) (hy : Nat.gcd y b = 1) :
    Nat.gcd (x*y) b = 1 := by rw [Nat.gcd_mul_left_left_of_gcd_eq_one hy, hx]

/-- Difference of two product identities. A denominator unit for d/a
and the numerator p clear the fractions without dividing modulo b. -/
theorem identity {p a q c r d m n : Nat} (h : m*d=n*a) :
    (p*m)*(q*c) + (q*m)*(p*d) + (p*n)*(r*a) =
    (p*m)*(r*d) + (q*m)*(p*c) + (p*n)*(q*a) := by
  have t (s : Nat) : (p*m)*(s*d) = (p*n)*(s*a) := by
    calc
      _ = (p*s)*(m*d) := by ac_rfl
      _ = (p*s)*(n*a) := by rw [h]
      _ = _ := by ac_rfl
  have tq : (q*m)*(p*d) = (p*n)*(q*a) := by
    rw [← t q]; ac_rfl
  rw [t r, tq]
  ac_rfl

/-- Cancel the digit gap g before taking any residues. -/
theorem normalize {A B C U V W U' V' W' t g : Nat} (hg : 0 < g)
    (h : A*(t+g*W) + B*(t+g*V') + C*(t+g*U') =
         A*(t+g*W') + B*(t+g*V) + C*(t+g*U)) :
    A*W+B*V'+C*U' = A*W'+B*V+C*U := by
  have split (x y z : Nat) :
      A*(t+g*x) + B*(t+g*y) + C*(t+g*z) =
      (A*t+B*t+C*t) + g*(A*x+B*y+C*z) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [split,split] at h
  exact Nat.mul_left_cancel hg (Nat.add_left_cancel h)

theorem one_step {A B C U V W U' V' W' i b : Nat} (hb : 3 ≤ b)
    (hA : Nat.gcd A b = 1) (hu : U % b^i = U' % b^i) (hv : V % b^i = V' % b^i)
    (h : A*W+B*V'+C*U' = A*W'+B*V+C*U) :
    (A%b*(W/b^i%b)+B%b*(V'/b^i%b)+C%b*(U'/b^i%b))%b =
    (A%b*(W'/b^i%b)+B%b*(V/b^i%b)+C%b*(U/b^i%b))%b := by
  have hw := bottom_prefix hA hu hv h
  have hd := div_identity (Nat.pow_pos (by omega : 0 < b)) hu hv hw h
  rw [← digits_mod, ← digits_mod, hd]

theorem neq_step {A B X Y b : Nat} (hb : 3 ≤ b) (hB : Nat.gcd B b = 1)
    (h : A*Y % b = (A*X+B) % b) : X ≠ Y := by
  intro e
  subst Y
  have hdiv : b ∣ B := by
    have h' : (B + A*X) % b = (0 + A*X) % b := by rw [Nat.zero_add, h, Nat.add_comm]
    have := mod_cancel_add h'
    exact Nat.dvd_iff_mod_eq_zero.mpr (by simpa using this)
  rw [Nat.gcd_eq_right hdiv] at hB
  omega

/-- If the four corners existed then adjacent output bits would have
to differ. The opposite corners would coincide, forcing both B=C and
B+C=0 modulo b, impossible for a unit B in base b ≥ 3. -/
theorem no_rectangle {b A B C : Nat} {x y z w : Bool}
    (hb : 3 ≤ b) (hB : Nat.gcd B b = 1) (hC : Nat.gcd C b = 1)
    (hy : A*y.toNat%b = (A*x.toNat+B)%b)
    (hz : A*z.toNat%b = (A*x.toNat+C)%b)
    (hw : A*w.toNat%b = (A*x.toNat+B+C)%b) : False := by
  have hxy := neq_step hb hB hy
  have hxz := neq_step hb hC hz
  have hyw := neq_step hb hC (hw.trans (mod_congr_add hy.symm))
  have eyz : y=z := by
    cases x <;> cases y <;> cases z <;> simp_all only [Bool.toNat, reduceCtorEq, ne_eq, not_true_eq_false, not_false_eq_true]
  have exw : x=w := by
    cases x <;> cases y <;> cases w <;> simp_all only [Bool.toNat, reduceCtorEq, ne_eq, not_true_eq_false, not_false_eq_true]
  rw [← eyz] at hz
  rw [← exw] at hw
  have ebc : B%b=C%b := mod_cancel_add (z:=A*x.toNat) (by
    rw [Nat.add_comm B, Nat.add_comm C, ← hy, ← hz])
  have sum : (B+C)%b=0 := by
    have h : (B+C+A*x.toNat)%b = (0+A*x.toNat)%b := by
      rw [Nat.add_comm (B+C), ← Nat.add_assoc, Nat.zero_add, ← hw]
    simpa using mod_cancel_add h
  have two : b ∣ B*2 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.mul_two, ← Nat.add_mod_mod B B, ebc,Nat.add_mod_mod,sum]
  have : b ∣ 2 := cancel_coprime_dvd (by rw [Nat.gcd_comm]; exact hB) two
  have := Nat.le_of_dvd (by decide : 0 < 2) this
  omega

theorem unit_mod {x b : Nat} (hx : Nat.gcd x b = 1) :
    Nat.gcd (x%b) b = 1 := by rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hx

def outBit (b e : Nat) (z : Nat × Nat) := bits b e (z.1*z.2)

/-- Fix the 00 corner x as reference. Only the residue of the first
coordinate of y varies in the coefficients of the integer identity. -/
theorem affine_step {b d e k p a i : Nat} {x y : Nat × Nat}
    (hb : 3 ≤ b) (hd : d < e) (hi : i < k)
    (hx : Row b d e k p a x) (hy : Row b d e k p a y) (hq : y.1%b=x.1%b)
    (hu : Agree (leftBits b e a) x y i) (hv : Agree (rightBits b e p) x y i)
    (lu : leftBits b e a x i = false) (rv : rightBits b e p x i = false) :
    (p*den a x.2%b)*(outBit b e y i).toNat%b =
    ((p*den a x.2%b)*(outBit b e x i).toNat +
      (x.1*den a x.2%b)*(rightBits b e p y i).toNat +
      (p*num a x.2%b)*(leftBits b e a y i).toNat)%b := by
  have I := identity (p:=p) (q:=y.1) (c:=y.2) (r:=x.1) hx.ratio
  rw [affine hd hy.bot, affine hd hx.right, affine hd hx.left, affine hd hx.bot,
      affine hd hy.right, affine hd hy.left] at I
  have u := ((norm_agree (x:=x.1*a) (y:=y.1*a) (e:=e) hb
      (show i ≤ k by omega)).mp hu).symm
  have v := ((norm_agree (x:=p*x.2) (y:=p*y.2) (e:=e) hb
      (show i ≤ k by omega)).mp hv).symm
  have E := one_step hb (unit_mul hx.punit hx.dunit) u v
    (normalize (by omega : 0 < e-d) I)
  have Q : y.1*den a x.2%b = x.1*den a x.2%b := by
    rw [Nat.mul_mod, Nat.mul_mod x.1, hq]
  simp only [norm_digit hb hi, Q] at E
  unfold leftBits at lu
  unfold rightBits at rv
  rw [lu,rv] at E
  simpa only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero] using E

end Corner

/-- At each prefix, at least one pair of digits cannot occur.
Only the residue of q needs to be fixed in the row. -/
theorem joint_short {b d e k p a : Nat} {S : Nat × Nat → Prop}
    (hb : 3 ≤ b) (hd : d < e)
    (hS : ∀ z, S z → Row b d e k p a z)
    (hq : ∀ x y, S x → S y → x.1%b=y.1%b) :
    ∀ i, i < k → ∀ x, S x → ∃ t u : Bool, ∀ y, S y →
      Agree (leftBits b e a) x y i → Agree (rightBits b e p) x y i →
      leftBits b e a y i = t → rightBits b e p y i ≠ u := by
  intro i hi r _
  let F (z : Nat × Nat) := S z ∧ Agree (leftBits b e a) r z i ∧ Agree (rightBits b e p) r z i
  let Has (t u : Bool) := ∃ z, F z ∧ leftBits b e a z i = t ∧ rightBits b e p z i = u
  by_cases f : ∀ t u, Has t u
  · obtain ⟨x,hx,lx,rx⟩ := f false false
    obtain ⟨y,hy,ly,ry⟩ := f false true
    obtain ⟨z,hz,lz,rz⟩ := f true false
    obtain ⟨w,hw,lw,rw'⟩ := f true true
    have H := hS x hx.1
    have step (s : Nat × Nat) (hs : F s) :=
      Corner.affine_step hb hd hi H (hS s hs.1) (hq _ _ hs.1 hx.1)
        (fun j hj => (hx.2.1 j hj).symm.trans (hs.2.1 j hj))
        (fun j hj => (hx.2.2 j hj).symm.trans (hs.2.2 j hj)) lx rx
    have Y := step y hy
    have Z := step z hz
    have W := step w hw
    simp only [ly,ry,lz,rz,lw,rw',Bool.toNat_true,Bool.toNat_false,
      Nat.mul_zero,Nat.mul_one,Nat.add_zero] at Y Z W
    exact False.elim (Corner.no_rectangle hb
      (Corner.unit_mod (Corner.unit_mul H.qunit H.dunit))
      (Corner.unit_mod (Corner.unit_mul H.punit H.nunit)) Y Z W)
  · apply Classical.byContradiction
    intro h
    apply f
    intro t u
    apply Classical.byContradiction
    intro he
    exact h ⟨t,u,fun y hy hu hv ly ry => he ⟨y,⟨hy,hu,hv⟩,ly,ry⟩⟩

end DP.Gen
