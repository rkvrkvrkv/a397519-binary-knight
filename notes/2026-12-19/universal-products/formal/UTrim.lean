import UBase
import Encode

/-!
Trailing zeros.  A k-digit word with digits 0,e is e times a word
of zeros and ones.  In each product, the total trailing power of b
can be recovered after cancelling e².  This also works for composite
bases, including e² ≡ 0 mod b.

The stripped factors have unambiguous inverses at a fixed original
length.  Their order may change, so the decoder sorts within and between
the two pairs again.  No exponents need to be recorded.
-/

namespace DP.Gen
namespace Trim

private def Dig (b e x : Nat) : Prop :=
  ∀ i, x / b^i % b = 0 ∨ x / b^i % b = e

private theorem next {b e x : Nat} (h : Dig b e x) : Dig b e (x/b) := by
  intro i
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
  exact h (i+1)

private theorem full {b e k x : Nat} (hb : 0 < b) (h : Allowed b 0 e k x) :
    Dig b e x := by
  intro i
  by_cases hi : i < k
  · exact h.2.2 i hi
  · have hlt : x < b^i := Nat.lt_of_lt_of_le h.2.1
      (Nat.pow_le_pow_right hb (by omega))
    exact Or.inl (by rw [Nat.div_eq_of_lt hlt, Nat.zero_mod])

private theorem digit_dvd {b e x : Nat} (hb : 1 < b) (h : Dig b e x) :
    e ∣ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h0 : x = 0
    · rw [h0]; exact Nat.dvd_zero _
    have hs := ih (x/b) (Nat.div_lt_self (by omega) hb) (next h)
    have h1 := h 0
    simp only [Nat.pow_zero, Nat.div_one] at h1
    have hu : e ∣ x%b := by
      rcases h1 with h1|h1
      · rw [h1]; exact Nat.dvd_zero _
      · rw [h1]; exact Nat.dvd_refl _
    exact (Nat.mod_add_div x b) ▸ Nat.dvd_add hu (Nat.dvd_mul_left_of_dvd hs b)

private theorem normalize {b e x : Nat} (hb : 1 < b) (hx : 0 < x)
    (h : Dig b e x) :
    ∃ t u, x = b^t * u ∧ u%b = e ∧ Dig b e u := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hz : x % b = 0
    · have hp : 0 < x/b :=
        Nat.div_pos (Nat.le_of_dvd hx (Nat.dvd_iff_mod_eq_zero.mpr hz)) (by omega)
      obtain ⟨t,u,rep,lo,bits⟩ := ih (x/b) (Nat.div_lt_self hx hb) hp (next h)
      refine ⟨t+1,u,?_,lo,bits⟩
      rw [Nat.pow_succ', Nat.mul_assoc, ← rep]
      simpa only [hz,Nat.zero_add] using (Nat.mod_add_div x b).symm
    · have h0 := h 0
      simp only [Nat.pow_zero, Nat.div_one] at h0
      exact ⟨0,x,by simp,h0.resolve_left hz,h⟩

private theorem unit {b e u : Nat} (hb : 1 < b) (lo : u%b = e) (h : Dig b e u) :
    ∃ a : Nat, u = e*a ∧ a%b = 1 := by
  obtain ⟨v,hv⟩ := digit_dvd hb (next h)
  refine ⟨1+b*v, ?_, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]⟩
  have E := Nat.mod_add_div u b
  rw [lo,hv,Nat.mul_left_comm b e] at E
  rw [Nat.mul_add,Nat.mul_one,E]

theorem balance {b i j a c : Nat} (hb : 0 < b) (ha : a%b ≠ 0) (hc : c%b ≠ 0)
    (h : b^i * a = b^j * c) : a = c := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at h
      rw [h, Nat.mul_mod_right] at ha
      contradiction
  | succ i ih =>
    cases j with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at h
      rw [← h, Nat.mul_mod_right] at hc
      contradiction
    | succ j =>
      rw [Nat.pow_succ', Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc] at h
      exact ih (Nat.eq_of_mul_eq_mul_left hb h)

private theorem cancel {b e i j x u v w : Nat} (hb : 1 < b) (he : 0 < e)
    (hx : ∃ t, x = e*t ∧ t%b = 1) (hu : ∃ t, u = e*t ∧ t%b = 1)
    (hv : ∃ t, v = e*t ∧ t%b = 1) (hw : ∃ t, w = e*t ∧ t%b = 1)
    (h : b^i * (x*w) = b^j * (u*v)) : x*w = u*v := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨p,rfl,hp⟩ := hu
  obtain ⟨q,rfl,hq⟩ := hv
  obtain ⟨c,rfl,hc⟩ := hw
  rw [Nat.mul_mul_mul_comm e a, Nat.mul_mul_mul_comm e p,
    Nat.mul_left_comm (b^i), Nat.mul_left_comm (b^j)] at h
  have eq : a*c = p*q := balance (by omega : 0 < b)
    (by rw [Nat.mul_mod,ha,hc,Nat.one_mul,Nat.mod_eq_of_lt hb]; decide)
    (by rw [Nat.mul_mod,hp,hq,Nat.one_mul,Nat.mod_eq_of_lt hb]; decide)
    (Nat.mul_left_cancel (Nat.mul_pos he he) h)
  rw [Nat.mul_mul_mul_comm e a,Nat.mul_mul_mul_comm e p,eq]

private def InRange (b k u x : Nat) : Prop :=
  b^(k-1) ≤ x ∧ x < b^k ∧ ∃ t, x = b^t*u

noncomputable def restore (b k u : Nat) : Nat :=
  Classical.epsilon (InRange b k u)

private theorem no_shorter {b k u x y : Nat} (hb : 0 < b) (hk : 0 < k)
    (hx : InRange b k u x) (hy : InRange b k u y) : x ≤ y := by
  obtain ⟨xl,xh,i,xi⟩ := hx
  obtain ⟨yl,yh,j,yj⟩ := hy
  rcases Nat.lt_or_ge j i with e|e
  · have hy' := Nat.mul_le_mul_left b yl
    rw [← Nat.pow_succ',show (k-1).succ = k by omega,yj,← Nat.mul_assoc,← Nat.pow_succ'] at hy'
    have h := Nat.mul_le_mul_right u (Nat.pow_le_pow_right hb e)
    omega
  · rw [xi,yj]
    exact Nat.mul_le_mul_right u (Nat.pow_le_pow_right hb e)

theorem invert {b e k x : Nat} (hb : 1 < b) (he : 0 < e) (hk : 0 < k)
    (hx : Allowed b 0 e k x) :
    ∃ t u, x = b^t*u ∧ Clean b 0 e k u ∧ restore b k u = x ∧
      ∃ a, u = e*a ∧ a%b = 1 := by
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < b)) hx.1
  obtain ⟨t,u,rep,lo,h⟩ := normalize hb pos (full (by omega) hx)
  have cut : u < b^k := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left u
    (Nat.pow_pos (by omega : 0 < b) (n:=t))) (rep ▸ hx.2.1)
  have r : InRange b k u x := ⟨hx.1,hx.2.1,t,rep⟩
  have rr : InRange b k u (restore b k u) := Classical.epsilon_spec ⟨x,r⟩
  exact ⟨t,u,rep,⟨⟨cut,fun i _ => h i⟩,by
    intro hd
    exact (Nat.ne_of_gt he) (lo.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hd))⟩,
    Nat.le_antisymm (no_shorter (by omega) hk rr r) (no_shorter (by omega) hk r rr), unit hb lo h⟩

private def decode (f : Nat → Nat) (r : Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat :=
  let X := max (f r.1) (f r.2.2.2)
  let W := min (f r.1) (f r.2.2.2)
  let U := max (f r.2.1) (f r.2.2.1)
  let V := min (f r.2.1) (f r.2.2.1)
  if X < U then (U,X,W,V) else (X,U,V,W)

private theorem paired {b e k x y X Y : Nat} {f : Nat → Nat}
    (hx : Clean b 0 e k x) (hy : Clean b 0 e k y)
    (fx : f x = X) (fy : f y = Y) (hle : Y ≤ X) :
    ∃ a c : Nat, Clean b 0 e k a ∧ Clean b 0 e k c ∧
      c ≤ a ∧ a*c = x*y ∧ max (f a) (f c) = X ∧ min (f a) (f c) = Y := by
  rcases Nat.le_total y x with h|h
  · exact ⟨x,y,hx,hy,h,rfl,by omega,by omega⟩
  · exact ⟨y,x,hy,hx,h,Nat.mul_comm _ _,by omega,by omega⟩

private theorem ordered {b e k x u v w : Nat}
    (hx : Clean b 0 e k x) (hu : Clean b 0 e k u)
    (hv : Clean b 0 e k v) (hw : Clean b 0 e k w)
    (hvu : v ≤ u) (hux : u < x) (heq : x*w = u*v) :
    CleanCollision b 0 e k (x,u,v,w) := by
  have hw0 : 0 < w := Nat.pos_of_ne_zero (fun eq => hw.2 (by rw [eq]; exact Nat.dvd_zero _))
  have hwv : w < v := by
    apply Nat.lt_of_mul_lt_mul_left (a := u)
    rw [← heq]
    exact Nat.mul_lt_mul_of_pos_right hux hw0
  exact ⟨hx,hu,hv,hw,hwv,hvu,hux,heq⟩

private theorem resort {b e k x u v w X U V W : Nat} {f : Nat → Nat}
    (hx : Clean b 0 e k x) (hu : Clean b 0 e k u)
    (hv : Clean b 0 e k v) (hw : Clean b 0 e k w)
    (fx : f x = X) (fu : f u = U) (fv : f v = V) (fw : f w = W)
    (hwv : W < V) (hvu : V ≤ U) (hux : U < X) (heq : x*w = u*v) :
    ∃ r, CleanCollision b 0 e k r ∧ decode f r = (X,U,V,W) := by
  obtain ⟨x',w',hx',hw',h1,ep,fx',fw'⟩ := paired hx hw fx fw (by omega)
  obtain ⟨u',v',hu',hv',h2,eq,fu',fv'⟩ := paired hu hv fu fv hvu
  have E : x'*w' = u'*v' := ep.trans (heq.trans eq.symm)
  rcases Nat.lt_trichotomy u' x' with lt|same|gt
  · refine ⟨_,ordered hx' hu' hv' hw' h2 lt E,?_⟩
    simp only [decode,fx',fw',fu',fv',if_neg (Nat.not_lt.mpr (Nat.le_of_lt hux))]
  · have ne : x' ≠ 0 := fun h => hx'.2 (by rw [h]; exact Nat.dvd_zero _)
    rw [same] at E
    have same' := Nat.mul_left_cancel (Nat.pos_of_ne_zero ne) E
    rw [same,← same',fx'] at fu'
    omega
  · refine ⟨_,ordered hu' hx' hw' hv' h1 gt E.symm,?_⟩
    simp only [decode,fx',fw',fu',fv',if_pos hux]

theorem cover {b e k : Nat} (hb : 1 < b) (he : 0 < e) (hk : 0 < k)
    (R : Nat × Nat × Nat × Nat) (hr : Collision b 0 e k R) :
    ∃ r, CleanCollision b 0 e k r ∧ decode (restore b k) r = R := by
  rcases R with ⟨X,U,V,W⟩
  change Allowed b 0 e k X ∧ Allowed b 0 e k U ∧ Allowed b 0 e k V ∧ Allowed b 0 e k W ∧
    W < V ∧ V ≤ U ∧ U < X ∧ X*W = U*V at hr
  obtain ⟨hX,hU,hV,hW,hwv,hvu,hux,h⟩ := hr
  obtain ⟨i,x,ex,hx,fx,ux⟩ := invert hb he hk hX
  obtain ⟨j,u,eu,hu,fu,uu⟩ := invert hb he hk hU
  obtain ⟨l,v,ev,hv,fv,uv⟩ := invert hb he hk hV
  obtain ⟨m,w,ew,hw,fw,uw⟩ := invert hb he hk hW
  rw [ex,ew,eu,ev,Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (b^j) u,
    ← Nat.pow_add,← Nat.pow_add] at h
  exact resort hx hu hv hw fx fu fv fw hwv hvu hux (cancel hb he ux uu uv uw h)

end Trim

/-- Transferring a collision code from stripped to fixed-length words
has no cost. This includes digits e not relatively prime to b. -/
theorem trim_codes {b e k B : Nat} (hb : 3 ≤ b) (he : 0 < e) (_heb : e < b) (hk : 0 < k)
    (hc : Codes (CleanCollision b 0 e k) B) : Codes (Collision b 0 e k) B :=
  coded_image hc _ (Trim.cover (by omega) he hk)

/-- For nonzero lower digit, no trimming is necessary. -/
theorem untrim_codes {b d e k B : Nat} (hb : 3 ≤ b) (hd : d < e) (he : e < b) (hk : 0 < k)
    (hc : Codes (CleanCollision b d e k) B) : Codes (Collision b d e k) B := by
  by_cases h : d = 0
  · subst d
    exact trim_codes hb hd he hk hc
  have lift {x : Nat} (hx : Allowed b d e k x) : Clean b d e k x := by
    refine ⟨hx.2,?_⟩
    intro dv
    have low := hx.2.2 0 hk
    simp only [Nat.pow_zero,Nat.div_one,Nat.dvd_iff_mod_eq_zero.mp dv] at low
    omega
  apply coded_image hc id
  intro r hr
  obtain ⟨hx,hu,hv,hw,ord⟩ := hr
  exact ⟨r,⟨lift hx,lift hu,lift hv,lift hw,ord⟩,rfl⟩

end DP.Gen
