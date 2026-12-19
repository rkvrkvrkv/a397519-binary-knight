import UBase
import UDiff
import Ratio

/-!
Ratio normalization in every integer base b ≥ 3.

Each positive difference of two words is a digit gap times a power of b
times a unit congruent to ±1. In a reduced ratio of two such differences,
the exponents coincide whenever neither reduced entry is divisible by b.
This also covers composite bases and digit gaps with factors dividing b.
-/
namespace DP.Gen

namespace UnitRatio

/-- Enough cancellation for comparing two powers, including composite b. -/
private theorem levels {b i j p r q s : Nat} (hb : 0 < b)
    (hp : ¬ b ∣ p) (hr : Nat.gcd r b = 1)
    (h : b^i*(p*r) = b^j*(q*s)) : j ≤ i := by
  apply Nat.le_of_not_gt
  intro hji
  have ed : b^(i+1) ∣ b^i * (p*r) := by
    rw [h]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) (Nat.dvd_mul_right _ _)
  rw [Nat.pow_succ] at ed
  have dd := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hb) ed
  rw [Nat.mul_comm] at dd
  exact hp (cancel_coprime_dvd (by rw [Nat.gcd_comm]; exact hr) dd)

private theorem inherit_unit {p r b : Nat} (h : p ∣ r) (hr : Nat.gcd r b = 1) :
    Nat.gcd p b = 1 := by
  apply Nat.eq_one_of_dvd_one
  have h1 := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left p b) h)
    (Nat.gcd_dvd_right p b)
  rwa [hr] at h1

private theorem same_sign {b p q r s : Nat} (h : q*r = p*s)
    (hmod : r%b=s%b) (hg : Nat.gcd r b = 1) : p%b=q%b := by
  have h1 : r*p % b = r*q % b := by
    rw [Nat.mul_comm r q, h, Nat.mul_comm r p,
        ← Nat.mul_mod_mod p r, hmod, Nat.mul_mod_mod]
  have h2 : ∀ x y, r*x % b = r*y % b → y ≤ x → x%b=y%b := by
    intro x y he hy
    have hu : b ∣ r*(x-y) := by
      rw [Nat.mul_sub]
      have := Nat.mod_add_div (r*x) b
      have := Nat.mod_add_div (r*y) b
      exact ⟨r*x/b-r*y/b, by rw [Nat.mul_sub]; omega⟩
    obtain ⟨d,hd⟩ := cancel_coprime_dvd (by rw [Nat.gcd_comm]; exact hg) hu
    rw [show x = y + b*d by omega, Nat.add_mul_mod_self_left]
  rcases Nat.le_total p q with hp | hq
  · exact (h2 q p h1.symm hp).symm
  · exact h2 p q h1 hq

private theorem residue_sign {b p q r s : Nat} (hb : 3 ≤ b)
    (h : q*r = p*s) (hg : Nat.gcd r b = 1)
    (hr : r%b=1 ∨ r%b=b-1) (hs : s%b=1 ∨ s%b=b-1) :
    p%b=q%b ∨ b ∣ p+q := by
  by_cases he : r%b=s%b
  · exact Or.inl (same_sign h he hg)
  right
  have H : b ∣ r+s := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, show r%b+s%b=b by omega, Nat.mod_self]
  apply cancel_coprime_dvd (by rw [Nat.gcd_comm]; exact hg)
  rw [Nat.mul_add, Nat.mul_comm r q, h, Nat.mul_comm r p, ← Nat.mul_add]
  exact Nat.dvd_trans H (Nat.dvd_mul_left _ _)

/-- Test p : q by two nonzero word differences in the same proportion. -/
theorem reduced {b d e k X U V W p q : Nat} (hb : 3 ≤ b) (hd : d < e)
    (hx : Clean b d e k X) (hu : Clean b d e k U) (hv : Clean b d e k V)
    (hw : Clean b d e k W) (hX : V < X) (hU : W < U)
    (hdx : p ∣ X) (hdu : q ∣ U) (hg : Nat.gcd p q = 1)
    (h : q*(X-V) = p*(U-W)) :
    Nat.gcd p b = 1 ∧ Nat.gcd q b = 1 ∧ (p%b=q%b ∨ b ∣ p+q) := by
  obtain ⟨i,r,_,hr,rs,rg⟩ := diff_unit hb hd hx hv hX
  obtain ⟨j,s,_,hs,ss,sg⟩ := diff_unit hb hd hu hw hU
  have E : b^i*(q*r) = b^j*(p*s) := by
    apply Nat.mul_left_cancel (Nat.sub_pos_of_lt hd)
    rw [hr,hs] at h
    calc
      _ = q * ((e-d)*b^i*r) := by ac_rfl
      _ = p * ((e-d)*b^j*s) := h
      _ = _ := by ac_rfl
  have le := levels (by omega : 0 < b) (fun hdq => hu.2 (Nat.dvd_trans hdq hdu)) rg E
  have ge := levels (by omega : 0 < b) (fun hdp => hx.2 (Nat.dvd_trans hdp hdx)) sg E.symm
  have ij := Nat.le_antisymm ge le
  subst j
  have eq := Nat.mul_left_cancel (Nat.pow_pos (by omega : 0 < b)) E
  have pr : p ∣ r := cancel_coprime_dvd hg (by rw [eq]; exact Nat.dvd_mul_right _ _)
  have qs : q ∣ s := cancel_coprime_dvd (by rw [Nat.gcd_comm]; exact hg)
    (by rw [← eq]; exact Nat.dvd_mul_right _ _)
  exact ⟨inherit_unit pr rg, inherit_unit qs sg, residue_sign hb eq rg rs ss⟩

end UnitRatio

/-- Arrange the four words into a rectangle with a small reduced first ratio.
Both reduced ratios have numerator and denominator prime to the base. -/
theorem witness {b d e k : Nat} (hb : 3 ≤ b) (hd : d < e) (_he : e < b) (_hk : 0 < k)
    (r) (h : CleanCollision b d e k r) :
    ∃ X, Clean b d e k X ∧ ∃ p, (p ∣ X ∧ 0 < p ∧ p*p < b^k) ∧
      ∃ z, Row b d e k p (X/p) z ∧ ratioDecode X p z.1 z.2 = r := by
  rcases r with ⟨X,U,V,W⟩
  change Clean b d e k X ∧ Clean b d e k U ∧ Clean b d e k V ∧ Clean b d e k W ∧
    W < V ∧ V ≤ U ∧ U < X ∧ X*W = U*V at h
  obtain ⟨wx,wu,wv,ww,hwv,hvu,hux,heq⟩ := h
  have hW : 0 < W := Nat.pos_of_ne_zero (fun e => ww.2 (e ▸ Nat.dvd_zero _))
  obtain ⟨p,q,a,c,hqp,hq,hc,hca,hg,hp2,hx,hw,hu,hv⟩ :=
    small_ratio hW hwv hvu hux heq wx.1.1
  have hp : 0 < p := by omega
  have ha : 0 < a := by omega
  refine ⟨X,wx,p,⟨⟨a,hx⟩,hp,hp2⟩,(q,c),?_,ratioDecode_eq hp hx hw hu hv⟩
  rw [hx,Nat.mul_div_cancel_left _ hp]
  rw [hx] at wx
  rw [hw] at ww
  have wl : Clean b d e k (q*a) := by
    rcases Nat.le_total (p*c) (q*a) with hl | hl
    · rwa [← show U=q*a from by omega]
    · rwa [← show V=q*a from by omega]
  have wr : Clean b d e k (p*c) := by
    rcases Nat.le_total (p*c) (q*a) with hl | hl
    · rwa [← show V=p*c from by omega]
    · rwa [← show U=p*c from by omega]
  obtain ⟨pu,qu,sign⟩ := UnitRatio.reduced hb hd wx wl wr ww
    (Nat.mul_lt_mul_of_pos_left hca hp) (Nat.mul_lt_mul_of_pos_left hca hq)
    (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _) hg
    (by rw [← Nat.mul_sub, ← Nat.mul_sub, Nat.mul_left_comm])
  have gpos := Nat.gcd_pos_of_pos_left c ha
  have af : den a c * Nat.gcd a c = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a c)
  have cf : num a c * Nat.gcd a c = c := Nat.div_mul_cancel (Nat.gcd_dvd_right a c)
  have factor : den a c * c = num a c * a := by
    calc
      _ = den a c * (num a c * Nat.gcd a c) := by rw [cf]
      _ = _ := by rw [Nat.mul_left_comm,af]
  have gu : Nat.gcd (den a c) (num a c) = 1 := by
    apply Nat.mul_right_cancel gpos
    rw [← Nat.gcd_mul_right, af, cf, Nat.one_mul]
  have pd : den a c ∣ p*a := Nat.dvd_trans ⟨_,af.symm⟩ (Nat.dvd_mul_left _ _)
  have qd : num a c ∣ p*c := Nat.dvd_trans ⟨_,cf.symm⟩ (Nat.dvd_mul_left _ _)
  obtain ⟨du,nu,_⟩ := UnitRatio.reduced hb hd wx wr wl ww
    (Nat.mul_lt_mul_of_pos_right hqp ha) (Nat.mul_lt_mul_of_pos_right hqp hc) pd qd gu
    (by rw [← Nat.sub_mul, ← Nat.sub_mul, Nat.mul_left_comm, ← factor, Nat.mul_left_comm])
  exact ⟨hq,hqp,hc,hca,pu,qu,nu,du,factor,sign,wx,wl,wr,ww⟩

end DP.Gen
