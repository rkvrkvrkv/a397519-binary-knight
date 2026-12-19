import Ratio

/-!
A uniform divisor bound as a permutation-free encoding theorem.

For each positive n we build an injection of its divisors into a bounded
interval of naturals of length t. For every D, the construction gives
t^D ≤ C(D) n with C(D) independent of n. All estimates are integral.
The proof strips the full power of the least nontrivial divisor. Only
small divisors p < 2^D need an overhead, at most (D+1)^D each.
-/

namespace DP

/-- An encoding of all positive divisors of n by numbers below t. -/
def DivisorCode (n t : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ d : Nat, d ∣ n → f d < t) ∧
    ∀ d e : Nat, d ∣ n → e ∣ n → f d = f e → d = e

namespace Divisor

/-- Least divisor among those at least 2, by descent. -/
private theorem least_aux (n u : Nat) (hu : 2 ≤ u) (hud : u ∣ n) :
    ∃ p : Nat, 2 ≤ p ∧ p ∣ n ∧ ∀ d : Nat, 2 ≤ d → d ∣ n → p ≤ d := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h : ∃ d : Nat, 2 ≤ d ∧ d ∣ n ∧ d < u
    · obtain ⟨d,h2,hd,hlt⟩ := h
      exact ih d hlt h2 hd
    · refine ⟨u, hu, hud, ?_⟩
      intro d h2 hd
      exact Nat.le_of_not_lt (fun hlt => h ⟨d,h2,hd,hlt⟩)

private theorem extract {p : Nat} (hp : 2 ≤ p) (n : Nat) (hn : 0 < n) :
    ∃ e m : Nat, n = p ^ e * m ∧ 0 < m ∧ ¬ p ∣ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨z,hz⟩ := hd
      have zpos : 0 < z := Nat.pos_of_mul_pos_left (hz ▸ hn : 0 < p * z)
      have zlt : z < n := by
        have h := Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) zpos
        rw [Nat.one_mul, ← hz] at h
        exact h
      obtain ⟨e,m,he,hm,hpm⟩ := ih z zlt zpos
      refine ⟨e+1,m,?_,hm,hpm⟩
      rw [hz, he, Nat.pow_succ', Nat.mul_assoc]
    · exact ⟨0,n,by simp,hn,hd⟩

private theorem gcd_one {p : Nat} (hp : 2 ≤ p)
    (hmin : ∀ a : Nat, 2 ≤ a → a ∣ p → p ≤ a) (d : Nat) (hd : ¬ p ∣ d) :
    Nat.gcd d p = 1 := by
  have gpos := Nat.gcd_pos_of_pos_right d (show 0 < p by omega)
  by_cases h : 2 ≤ Nat.gcd d p
  · have g := Nat.gcd_dvd_right d p
    have eq := Nat.le_antisymm (Nat.le_of_dvd (by omega) g) (hmin _ h g)
    have h' := Nat.gcd_dvd_left d p
    exact False.elim (hd (eq ▸ h'))
  · omega

/-- A divisor of p^e * m has some representation p^i * a with i ≤ e
and a ∣ m. Unique factorization is not needed for this direction. -/
private theorem split_dvd {p : Nat} (hp : 2 ≤ p)
    (hmin : ∀ a : Nat, 2 ≤ a → a ∣ p → p ≤ a)
    (e m d : Nat) (hd : d ∣ p ^ e * m) :
    ∃ i a : Nat, i ≤ e ∧ a ∣ m ∧ d = p ^ i * a := by
  induction e generalizing d with
  | zero => exact ⟨0,d,by omega,by simpa using hd,by simp⟩
  | succ e ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at hd
    by_cases h : p ∣ d
    · obtain ⟨v,hv⟩ := h
      rw [hv] at hd
      obtain ⟨i,a,hi,ha,hv'⟩ := ih v (Nat.dvd_of_mul_dvd_mul_left (by omega) hd)
      exact ⟨i+1,a,by omega,ha,by rw [hv, hv', Nat.pow_succ', Nat.mul_assoc]⟩
    · obtain ⟨i,a,hi,ha,he⟩ := ih d (cancel_coprime_dvd (gcd_one hp hmin d h) hd)
      exact ⟨i,a,by omega,ha,he⟩

private theorem enlarge {p e m t : Nat} (hp : 2 ≤ p)
    (hmin : ∀ a : Nat, 2 ≤ a → a ∣ p → p ≤ a)
    (code : DivisorCode m t) : DivisorCode (p ^ e * m) ((e+1)*t) := by
  classical
  obtain ⟨f,fb,fi⟩ := code
  have hex : ∀ d : Nat, ∃ w : Nat × Nat,
      d ∣ p ^ e * m → w.1 ≤ e ∧ w.2 ∣ m ∧ d = p ^ w.1 * w.2 := by
    intro d
    by_cases hd : d ∣ p ^ e * m
    · obtain ⟨i,a,h⟩ := split_dvd hp hmin e m d hd
      exact ⟨(i,a), fun _ => h⟩
    · exact ⟨(0,0), fun h => False.elim (hd h)⟩
  let w (d : Nat) := Classical.choose (hex d)
  have hw (d : Nat) (hd : d ∣ p ^ e * m) :
      (w d).1 ≤ e ∧ (w d).2 ∣ m ∧ d = p ^ (w d).1 * (w d).2 :=
    Classical.choose_spec (hex d) hd
  refine ⟨fun d => (w d).1 + (e+1)*f (w d).2, ?_, ?_⟩
  · intro d hd
    obtain ⟨hi,ha,_⟩ := hw d hd
    have H := Nat.mul_le_mul_left (e+1) (show f (w d).2 + 1 ≤ t from fb _ ha)
    rw [Nat.mul_succ] at H
    dsimp only
    omega
  · intro d v hd hv heq
    dsimp only at heq
    obtain ⟨hi,ha,hd'⟩ := hw d hd
    obtain ⟨hj,hb,hv'⟩ := hw v hv
    have he := congrArg (fun z => z % (e+1)) heq
    dsimp only at he
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : (w d).1 < e+1),
      Nat.mod_eq_of_lt (by omega : (w v).1 < e+1)] at he
    rw [he] at heq
    have hf := Nat.mul_left_cancel (by omega : 0 < e+1) (Nat.add_left_cancel heq)
    have hvv := fi _ _ ha hb hf
    rw [he, hvv] at hd'
    exact hd'.trans hv'.symm

private theorem large {p D : Nat} (e : Nat) (hp : 2 ^ D ≤ p) :
    (e+1)^D ≤ p^e := by
  calc
    (e+1)^D ≤ (2^e)^D := Nat.pow_le_pow_left Nat.lt_two_pow_self D
    _ = (2^D)^e := by rw [← Nat.pow_mul, Nat.mul_comm e D, Nat.pow_mul]
    _ ≤ p^e := Nat.pow_le_pow_left hp e

/-- Put q = e/(D+1). Then e+1 ≤ (D+1)(q+1) ≤ (D+1)2^q and qD ≤ e. -/
theorem exponent_bound (D e : Nat) : (e+1)^D ≤ (D+1)^D * 2^e := by
  let q := e / (D+1)
  have hq : (D+1) * q + e % (D+1) = e := Nat.div_add_mod e _
  have hm := Nat.mod_lt e (by omega : 0 < D+1)
  have hs : e+1 ≤ (D+1)*(q+1) := by rw [Nat.mul_succ]; omega
  have hq' : q * D ≤ e := by
    rw [Nat.mul_comm q D]
    rw [Nat.succ_mul D q] at hq
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hq))
  calc
    (e+1)^D ≤ ((D+1)*(q+1))^D := Nat.pow_le_pow_left hs D
    _ ≤ ((D+1)*2^q)^D := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ Nat.lt_two_pow_self) D
    _ = (D+1)^D * 2^(q*D) := by rw [Nat.mul_pow, Nat.pow_mul]
    _ ≤ (D+1)^D * 2^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hq')

private theorem count_aux (D n : Nat) (hn : 0 < n) (l : Nat)
    (hl : ∀ d : Nat, 2 ≤ d → d ∣ n → l ≤ d) :
    ∃ t : Nat, t^D ≤ ((D+1)^D)^(2^D-l) * n ∧ DivisorCode n t := by
  let R := (D+1)^D
  have hr : 0 < R := Nat.pow_pos (by omega)
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n
      refine ⟨1, ?_, fun _ => 0, fun _ _ => Nat.zero_lt_one, ?_⟩
      · rw [Nat.one_pow, Nat.mul_one]
        exact Nat.pow_pos hr
      · intro d u hd hu _
        exact (Nat.eq_one_of_dvd_one hd).trans (Nat.eq_one_of_dvd_one hu).symm
    obtain ⟨p,hp,hpn,hmin⟩ := least_aux n n (by omega) (Nat.dvd_refl _)
    have hlp := hl p hp hpn
    have hprime : ∀ a : Nat, 2 ≤ a → a ∣ p → p ≤ a :=
      fun a ha hd => hmin a ha (Nat.dvd_trans hd hpn)
    obtain ⟨e,m,he,hm,hpm⟩ := extract hp n hn
    have hepos : 0 < e := by
      by_cases hz : e = 0
      · rw [hz, Nat.pow_zero, Nat.one_mul] at he
        exact False.elim (hpm (he ▸ hpn))
      · omega
    have hm' : m < n := by
      have hpe : 1 < p^e :=
        Nat.lt_of_lt_of_le (by omega : 1 < p) (by
          have h := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ e)
          simpa using h)
      have h := Nat.mul_lt_mul_of_pos_right hpe hm
      rwa [Nat.one_mul, ← he] at h
    have hlm : ∀ d : Nat, 2 ≤ d → d ∣ m → p+1 ≤ d := by
      intro d h2 hd
      have hdn : d ∣ n := Nat.dvd_trans hd (by rw [he]; exact Nat.dvd_mul_left _ _)
      have hpd := hmin d h2 hdn
      have hne : p ≠ d := fun h => hpm (h ▸ hd)
      omega
    obtain ⟨t, htb, htc⟩ := ih m hm' hm (p+1) hlm
    rw [he]
    refine ⟨(e+1)*t, ?_, enlarge hp hprime htc⟩
    rw [Nat.mul_pow]
    by_cases hpbig : 2^D ≤ p
    · have hsmall : 2^D - (p+1) = 0 := by omega
      rw [hsmall, Nat.pow_zero, Nat.one_mul] at htb
      exact Nat.le_trans (Nat.mul_le_mul (large e hpbig) htb)
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos hr))
    · have he' : (e+1)^D ≤ R * p^e :=
        Nat.le_trans (exponent_bound D e) (Nat.mul_le_mul_left R (Nat.pow_le_pow_left hp e))
      have hc : R * R^(2^D-(p+1)) ≤ R^(2^D-l) := by
        rw [← Nat.pow_succ']
        exact Nat.pow_le_pow_right hr (by omega)
      calc
        (e+1)^D * t^D ≤ (R * p^e) * (R^(2^D-(p+1)) * m) := Nat.mul_le_mul he' htb
        _ = (R * R^(2^D-(p+1))) * (p^e * m) := by ac_rfl
        _ ≤ R^(2^D-l) * (p^e * m) := Nat.mul_le_mul_right _ hc

end Divisor

/-- Uniform power bound for the number of divisors, with the explicit
constant ((D+1)^D)^(2^D). For every positive integer n the witness t
bounds its divisor count by a one-to-one encoding. -/
theorem divisor_bound (D : Nat) :
    ∃ C : Nat, ∀ n : Nat, 0 < n → ∃ t : Nat, t ^ D ≤ C * n ∧
      ∃ f : Nat → Nat, (∀ d : Nat, d ∣ n → f d < t) ∧
        ∀ d e : Nat, d ∣ n → e ∣ n → f d = f e → d = e := by
  exact ⟨((D+1)^D)^(2^D), fun n hn =>
    Divisor.count_aux D n hn 0 (fun _ _ _ => Nat.zero_le _)⟩

end DP
