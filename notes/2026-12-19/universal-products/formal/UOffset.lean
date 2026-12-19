import UDiff
import UJoint

/-!
Shared low digits without a coprimality assumption on the digit gap.
Write h for the least i such that a divides g*b^i times a unit.
All right streams agree for h places. Congruent q's modulo b^s
force agreement for h+s left digits. Reading the next n digits past h
is always sufficient to recover a q below b^n.
-/
namespace DP.Gen.Offset
open Corner

def admissible (a b g i : Nat) : Prop :=
  ∃ r : Nat, Nat.gcd r b = 1 ∧ a ∣ g*b^i*r

structure Least (a b g h : Nat) : Prop where
  ok : admissible a b g h
  low : ∀ i, admissible a b g i → h ≤ i

private theorem minimal {P : Nat → Prop} (n : Nat) (hn : P n) :
    ∃ h, P h ∧ ∀ i, P i → h ≤ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ i, i < n ∧ P i
    · obtain ⟨i,hi,h⟩ := earlier
      exact ih i hi h
    · exact ⟨n, hn, fun i h => Nat.le_of_not_gt (fun e => earlier ⟨i,e,h⟩)⟩

variable {b d e k a p h n s : Nat}

theorem exists_least {z : Nat × Nat} (hb : 3 ≤ b) (hd : d < e)
    (hx : Row b d e k p a z) : ∃ h, Least a b (e-d) h := by
  have ha : 0 < a := Nat.lt_trans hx.cpos hx.clt
  obtain ⟨i,r,_,hr,_,hunit⟩ :=
    diff_unit hb hd hx.top hx.left (Nat.mul_lt_mul_of_pos_right hx.qlt ha)
  have he : admissible a b (e-d) i := by
    refine ⟨r,hunit,?_⟩
    rw [← hr, ← Nat.sub_mul]
    exact Nat.dvd_mul_left _ _
  obtain ⟨h,H,L⟩ := minimal i he
  exact ⟨h,H,L⟩

theorem agree_of_mod {x y m : Nat} (eq : x % b^m = y % b^m) : Agree (bits b e) x y m := by
  intro i hi
  have dv := Nat.pow_dvd_pow b (show i+1 ≤ m by omega)
  have v := congrArg (· % b^(i+1)) eq
  dsimp only at v
  rw [Nat.mod_mod_of_dvd _ dv, Nat.mod_mod_of_dvd _ dv, Nat.pow_succ] at v
  unfold bits
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, v]

/-- Every right entry has the same h low digits as the fixed top. -/
theorem right_top {x : Nat × Nat} (hb : 3 ≤ b) (hd : d < e)
    (low : Least a b (e-d) h) (hx : Row b d e k p a x) :
    Agree (bits b e) (p*a) (p*x.2) h := by
  obtain ⟨i,r,_,hr,_,hu⟩ := diff_unit hb hd hx.top hx.right
    (Nat.mul_lt_mul_of_pos_left hx.clt (Nat.lt_trans hx.qpos hx.qlt))
  have di : a ∣ den a x.2 * (p*a-p*x.2) := by
    rw [Nat.mul_sub, Nat.mul_left_comm (den a x.2) p x.2,hx.ratio]
    exact Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _)
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _)
  have hi : h ≤ i := by
    refine low.low i ⟨den a x.2*r,unit_mul hx.dunit hu,?_⟩
    rwa [Nat.mul_left_comm, ← hr]
  apply agree_of_mod
  apply mod_of_dvd_sub _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hx.clt))
  rw [hr]
  exact Nat.dvd_trans (Nat.pow_dvd_pow _ hi)
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _)

/-- Strip s powers from a multiple of the modulus, using g < b. -/
private theorem stripping {g r i : Nat} (hb : 3 ≤ b) (hg : 0 < g) (hg' : g < b)
    (hu : Nat.gcd r b = 1) (low : Least a b g h)
    (dvd : b^s*a ∣ g*b^i*r) : h+s ≤ i := by
  have si : s ≤ i := by
    apply Nat.le_of_not_gt; intro ht
    have div : b^(i+1) ∣ g*b^i*r := Nat.dvd_trans (Nat.pow_dvd_pow b (by omega : i+1 ≤ s))
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) dvd)
    rw [Nat.pow_succ, Nat.mul_comm g, Nat.mul_assoc, Nat.mul_comm g] at div
    have dv : b ∣ g := cancel_coprime_dvd (by rw [Nat.gcd_comm];exact hu)
      (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega : 0 < b)) div)
    exact Nat.not_lt_of_le (Nat.le_of_dvd hg dv) hg'
  have dj : admissible a b g (i-s) := by
    refine ⟨r,hu,?_⟩
    apply Nat.dvd_of_mul_dvd_mul_left (k:=b^s) (Nat.pow_pos (by omega))
    rw [← Nat.mul_assoc, Nat.mul_left_comm (b^s) g, ← Nat.pow_add, Nat.add_sub_of_le si]
    exact dvd
  have := low.low _ dj
  omega

private theorem left_ordered {x y : Nat × Nat} (hb : 3 ≤ b) (hd : d < e)
    (he : e < b) (low : Least a b (e-d) h)
    (hx : Row b d e k p a x) (hy : Row b d e k p a y)
    (eq : x.1 % b^s = y.1 % b^s) (lt : y.1 < x.1) :
    x.1*a % b^(h+s) = y.1*a % b^(h+s) := by
  have l := Nat.mul_lt_mul_of_pos_right lt (Nat.lt_trans hx.cpos hx.clt)
  obtain ⟨i,r,_,hr,_,hu⟩ := diff_unit hb hd hx.left hy.left l
  have hi : h+s ≤ i := by
    apply stripping hb (by omega : 0 < e-d) (by omega) hu low
    rw [← hr, ← Nat.sub_mul]
    exact Nat.mul_dvd_mul (mod_sub_dvd eq) (Nat.dvd_refl _)
  apply mod_of_dvd_sub _ (Nat.le_of_lt l)
  rw [hr]
  exact Nat.dvd_trans (Nat.pow_dvd_pow _ hi)
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _)

theorem left {x y : Nat × Nat} (hb : 3 ≤ b) (hd : d < e)
    (he : e < b) (low : Least a b (e-d) h)
    (hx : Row b d e k p a x) (hy : Row b d e k p a y)
    (eq : x.1 % b^s = y.1 % b^s) :
    Agree (leftBits b e a) x y (h+s) := by
  apply agree_of_mod (x:=x.1*a) (y:=y.1*a)
  rcases Nat.lt_trichotomy y.1 x.1 with h|h|h
  · exact left_ordered hb hd he low hx hy eq h
  · rw [h]
  · exact (left_ordered hb hd he low hy hx eq.symm h).symm

theorem resolve {x y : Nat × Nat} (hb : 3 ≤ b) (hd : d < e)
    (low : Least a b (e-d) h) (hx : Row b d e k p a x)
    (hy : Row b d e k p a y) (hp : p < b^n)
    (eq : Agree (leftBits b e a) x y (h+n)) : x.1 = y.1 := by
  have ha := Nat.lt_trans hx.cpos hx.clt
  by_cases lim : h+n ≤ k
  · obtain ⟨r,hu,hr⟩ := low.ok
    have go {u v : Nat × Nat} (uh : Row b d e k p a u) (vh : Row b d e k p a v)
        (eh : Agree (leftBits b e a) u v (h+n)) : b^n ∣ u.1 - v.1 := by
      have ne := mod_sub_dvd ((norm_agree hb lim).mp
        (show Agree (bits b e) (u.1*a) (v.1*a) (h+n) from eh))
      have dv : (e-d)*b^(h+n) ∣ (u.1-v.1)*a := by
        rw [Nat.sub_mul u.1 v.1 a, affine hd uh.left, affine hd vh.left, Nat.add_sub_add_left, ← Nat.mul_sub]
        exact Nat.mul_dvd_mul (Nat.dvd_refl _) ne
      have dz := Nat.dvd_trans dv (Nat.mul_dvd_mul (Nat.dvd_refl (u.1-v.1)) hr)
      rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_left_comm (u.1-v.1),
          Nat.mul_comm (u.1-v.1)] at dz
      apply cancel_coprime_dvd (q:=r) (by rw [Nat.gcd_comm]; exact Nat.gcd_pow_right_of_gcd_eq_one hu)
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (by omega : 0<e-d)
        (Nat.pow_pos (by omega : 0 < b))) dz
    have eu : x.1 % b^n = y.1 % b^n := by
      rcases Nat.le_total y.1 x.1 with hle|hle
      · exact mod_of_dvd_sub (go hx hy eq) hle
      · exact (mod_of_dvd_sub (go hy hx (fun i hi => (eq i hi).symm)) hle).symm
    rwa [Nat.mod_eq_of_lt (Nat.lt_trans hx.qlt hp),Nat.mod_eq_of_lt (Nat.lt_trans hy.qlt hp)] at eu
  · have tt := (agree_iff hx.left hy.left (Nat.le_refl k)).mp (fun j hj => eq j (by omega))
    rw [Nat.mod_eq_of_lt hx.left.1.1,Nat.mod_eq_of_lt hy.left.1.1] at tt
    exact Nat.mul_right_cancel ha tt

end DP.Gen.Offset
