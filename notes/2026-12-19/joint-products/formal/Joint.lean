import Row
import Shift

/-!
For fixed p and a, consider the three varying words U = qa, V = pc,
W = qc. Within a residue class for q (mod 4) and c (mod 8), a pair
of low prefixes for U,V cannot have four children. This gives a
ternary encoding per position without estimating the delay in a
single-ratio tree.
-/

namespace DP
namespace Joint

/-- All factors of an admissible word contain at most one factor of 2. -/
def strip (a : Nat) : Nat := if a%2 = 0 then a/2 else a

theorem strip_odd {k p a : Nat} (hk : 0 < k) (h : Word k (p*a)) :
    strip a % 2 = 1 := by
  have hn : a%4 ≠ 0 := by
    have low := word_low hk h
    rw [Nat.mul_mod] at low
    intro hz
    simp [hz] at low
  unfold strip
  split <;> omega

theorem strip_congr {a b : Nat} (h : a%8 = b%8) : strip a % 4 = strip b % 4 := by
  unfold strip
  split <;> split <;> omega

theorem strip_cross {a d : Nat} (h : a%2 = d%2) : strip a * d = strip d * a := by
  unfold strip
  rw [h]
  split
  · have ea : a = a / 2 * 2 := by omega
    have ed : d = d / 2 * 2 := by omega
    calc
      a / 2 * d = a / 2 * (d / 2 * 2) := congrArg (a / 2 * ·) ed
      _ = d / 2 * (a / 2 * 2) := by ac_rfl
      _ = d / 2 * a := congrArg (d / 2 * ·) ea.symm
  · exact Nat.mul_comm _ _

theorem odd_mul {a b : Nat} (ha : a%2 = 1) (hb : b%2 = 1) : a*b%2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

theorem odd_gcd {a : Nat} (ha : a%2 = 1) : Nat.gcd a 4 = 1 := by
  have h : Nat.gcd a 2 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec 2, ha]
    decide
  exact Nat.gcd_pow_right_of_gcd_eq_one (k:=2) h

/-- The stripped difference identity, written without subtraction. -/
theorem identity {p a q c r d : Nat} (h : a%2 = d%2) :
    (p*strip a)*(q*c) + (q*strip a)*(p*d) + (p*strip d)*(r*a) =
    (p*strip a)*(r*d) + (q*strip a)*(p*c) + (p*strip d)*(q*a) := by
  have t (s : Nat) : (p*strip a)*(s*d) = (p*strip d)*(s*a) := by
    calc
      _ = (p*s)*(strip a*d) := by ac_rfl
      _ = (p*s)*(strip d*a) := by rw [strip_cross h]
      _ = _ := by ac_rfl
  have tq : (q*strip a)*(p*d) = (p*strip d)*(q*a) := by
    rw [← t q]; ac_rfl
  rw [t r, tq]
  ac_rfl

/-- The paired lower prefixes of the upper entries determine the
lower prefix of the bottom entry. -/
theorem bottom_prefix {A B C U V W U' V' W' i : Nat} (hA : A%2 = 1)
    (hu : U % 4^i = U' % 4^i) (hv : V % 4^i = V' % 4^i)
    (h : A*W+B*V'+C*U' = A*W'+B*V+C*U) :
    W % 4^i = W' % 4^i := by
  have hm := congrArg (· % 4^i) h
  dsimp only at hm
  rw [← Nat.add_mod_mod _ (C*U), Shift.mod_congr_mul C hu, Nat.add_mod_mod] at hm
  have hn := Shift.mod_cancel_add hm
  rw [← Nat.add_mod_mod _ (B*V), Shift.mod_congr_mul B hv, Nat.add_mod_mod] at hn
  exact Shift.mod_cancel_mul (odd_gcd hA) (Shift.mod_cancel_add hn)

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

private theorem digits_mod (A B C X Y Z : Nat) :
    (A*X+B*Y+C*Z)%4 = (A%4*(X%4)+B%4*(Y%4)+C%4*(Z%4))%4 := by
  rw [Nat.add_mod, Nat.add_mod (A*X), Nat.mul_mod, Nat.mul_mod B, Nat.mul_mod C,
    ← Nat.add_mod (A%4*(X%4)) (B%4*(Y%4)), ← Nat.add_mod]

/-- With odd coefficients A,B,C, one diagonal of the two-by-two set
of possible (U,V) digits cannot occur in full. -/
private theorem impossible {A B C W W' V V' : Nat}
    (hA : A%2=1) (hB : B%2=1) (hC : C%2=1)
    (hw : 2 ≤ W%4) (hw' : 2 ≤ W'%4)
    (hv : V%4 = if B%4 = C%4 then 2 else 3)
    (hv' : V'%4 = if B%4 = C%4 then 3 else 2)
    (h : (A%4*(W%4) + B%4*(V'%4) + C%4*3)%4 =
         (A%4*(W'%4) + B%4*(V%4) + C%4*2)%4) : False := by
  rw [hv,hv'] at h
  have two {x : Nat} (h : x%2 = 1) : x%4 = 1 ∨ x%4 = 3 := by omega
  have digit {x : Nat} (h : 2 ≤ x%4) : x%4 = 2 ∨ x%4 = 3 := by omega
  rcases two hA with a | a <;> rcases two hB with b | b <;> rcases two hC with c | c <;>
    rcases digit hw with w | w <;> rcases digit hw' with w' | w' <;>
    rw [a,b,c,w,w'] at h <;> exact absurd h (by decide)

/-- For given residues the sign comparison is the same at every node. -/
def matching (p a q c : Nat) : Bool := decide (q * strip a % 4 = p * strip c % 4)

theorem matching_eq {p a q c r d : Nat} (hq : q%4 = r%4) (hc : c%8 = d%8) :
    matching p a q c = matching p a r d := by
  have h1 : q * strip a % 4 = r * strip a % 4 := by
    rw [Nat.mul_mod, Nat.mul_mod r, hq]
  have h2 := Shift.mod_congr_mul p (strip_congr hc)
  simp only [matching,h1,h2]

theorem forbid {k p a i : Nat} {y z : Nat × Nat} (hk : 0 < k) (hi : i < k)
    (hy : Row k p a y) (hz : Row k p a z)
    (hu : Agree (leftBits a) y z i) (hv : Agree (rightBits p) y z i)
    (lu : leftBits a y i = false) (lu' : leftBits a z i = true)
    (rv : rightBits p y i = !(matching p a y.1 z.2))
    (rv' : rightBits p z i = matching p a y.1 z.2) : False := by
  have hA := odd_mul hy.podd (strip_odd hk hy.top)
  have hB := odd_mul hy.qodd (strip_odd hk hy.top)
  have hC := odd_mul hz.podd (strip_odd hk hz.right)
  have hU := (agree_iff hy.left hz.left (by omega : i ≤ k)).mp hu
  have hV := (agree_iff hy.right hz.right (by omega : i ≤ k)).mp hv
  have hid := identity (p:=p) (q:=y.1) (c:=y.2) (r:=z.1) hz.apar
  have hw := bottom_prefix hA hU hV hid
  have h := div_identity (Nat.pow_pos (by decide : 0<4)) hU hV hw hid
  have m := congrArg (· % 4) h
  dsimp only at m
  have u : y.1*a / 4^i % 4 = 2 := by
    have := hy.left.2 i hi
    simp only [leftBits, bits, decide_eq_false_iff_not] at lu
    omega
  have u' : z.1*a / 4^i % 4 = 3 := by
    simpa only [leftBits, bits, decide_eq_true_eq] using lu'
  rw [digits_mod, digits_mod (p * strip a) _ _ (z.1*z.2 / 4^i),u,u'] at m
  apply impossible hA hB hC (hy.bot.2 i hi) (hz.bot.2 i hi) _ _ m
  · have := hy.right.2 i hi
    split <;> rename_i hh <;> simp [rightBits, bits, matching, hh] at rv <;> omega
  · have := hz.right.2 i hi
    split <;> rename_i hh <;> simp [rightBits, bits, matching, hh] at rv' <;> omega

end Joint

/-- The joint restriction for tree encoding. At each pair of lower
prefixes, one of the four possible next pairs is absent. -/
theorem joint {k p a : Nat} {S : Nat × Nat → Prop} (hk : 0 < k)
    (hS : ∀ z, S z → Row k p a z)
    (hqm : ∀ x y, S x → S y → x.1 % 4 = y.1 % 4)
    (hcm : ∀ x y, S x → S y → x.2 % 8 = y.2 % 8) :
    ∀ i, i < k → ∀ x, S x → ∃ b d : Bool, ∀ y, S y →
      Agree (leftBits a) x y i → Agree (rightBits p) x y i →
      leftBits a y i = b → rightBits p y i ≠ d := by
  intro i hi x hx
  let m := Joint.matching p a x.1 x.2
  by_cases he : ∃ y, S y ∧ Agree (leftBits a) x y i ∧ Agree (rightBits p) x y i ∧
      leftBits a y i = false ∧ rightBits p y i = !m
  · obtain ⟨y,hy,hu,hv,lu,rv⟩ := he
    refine ⟨true,m,?_⟩
    intro z hz hu' hv' lu' rv'
    have hm : m = Joint.matching p a y.1 z.2 :=
      Joint.matching_eq (hqm x y hx hy) (hcm x z hx hz)
    rw [hm] at rv rv'
    exact Joint.forbid hk hi (hS y hy) (hS z hz)
      (fun j hj => (hu j hj).symm.trans (hu' j hj))
      (fun j hj => (hv j hj).symm.trans (hv' j hj)) lu lu' rv rv'
  · exact ⟨false,!m,fun y hy hu hv lu rv => he ⟨y,hy,hu,hv,lu,rv⟩⟩

end DP
