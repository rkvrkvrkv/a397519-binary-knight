import Init

/-!
Product collisions and their small-ratio witnesses.

We write an unordered pair larger entry first and order distinct
equal-product pairs by their larger entry. No choice of a particular
square root, numeral base or digit alphabet is needed.
-/

namespace DP

/-- Euclid's lemma directly from the scaling law for gcd. -/
theorem cancel_coprime_dvd {p q x : Nat} (h : Nat.gcd p q = 1)
    (hd : p ∣ q * x) : p ∣ x := by
  have H := Nat.dvd_gcd (Nat.dvd_mul_right p x) hd
  rwa [Nat.gcd_mul_right, h, Nat.one_mul] at H

/-- Two distinct sorted pairs of positive numbers with the same product
and different larger entries have the indicated strict outer order. -/
theorem collision_order {X U V W : Nat} (hW : 0 < W)
    (hX : U < X) (hprod : X * W = U * V) : W < V := by
  apply Nat.lt_of_mul_lt_mul_left (a := U)
  rw [← hprod]
  exact Nat.mul_lt_mul_of_pos_right hX hW

/-- Reduce X/U using the gcd. -/
theorem factor_ratio {X U : Nat} (hU : 0 < U) (hX : U < X) :
    ∃ p q a : Nat, q < p ∧ 0 < q ∧ 0 < a ∧ Nat.gcd p q = 1 ∧
      X = p * a ∧ U = q * a := by
  let a := Nat.gcd X U
  have ha : 0 < a := Nat.gcd_pos_of_pos_left U (by omega)
  obtain ⟨p, hp⟩ := Nat.gcd_dvd_left X U
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right X U
  change X = a * p at hp
  change U = a * q at hq
  have hg : Nat.gcd p q = 1 := by
    apply Nat.mul_left_cancel ha
    rw [← Nat.gcd_mul_left, ← hp, ← hq, Nat.mul_one]
  rw [hp, hq] at hX
  rw [hq] at hU
  exact ⟨p, q, a, Nat.lt_of_mul_lt_mul_left hX, Nat.pos_of_mul_pos_left hU, ha, hg,
    hp.trans (Nat.mul_comm _ _), hq.trans (Nat.mul_comm _ _)⟩

/-- If the ratio is reduced, the second factor pair has the same
integer multiplier in its two entries. -/
theorem complete_ratio {X U V W p q a : Nat} (hW : 0 < W) (hV : V < X)
    (hprod : X * W = U * V) (hp : 0 < p) (ha : 0 < a)
    (hg : Nat.gcd p q = 1) (hx : X = p * a) (hu : U = q * a) :
    ∃ c : Nat, 0 < c ∧ c < a ∧ W = q * c ∧ V = p * c := by
  have hr : p * W = q * V := by
    apply Nat.mul_right_cancel ha
    rw [hx, hu] at hprod
    rw [Nat.mul_right_comm p W a, Nat.mul_right_comm q V a, hprod]
  obtain ⟨c, hc⟩ := cancel_coprime_dvd hg (x := V) (by rw [← hr]; exact Nat.dvd_mul_right _ _)
  have hw : W = q * c := by
    apply Nat.mul_left_cancel hp
    rw [hr, hc, Nat.mul_left_comm q p c]
  rw [hc, hx] at hV
  rw [hw] at hW
  exact ⟨c, Nat.pos_of_mul_pos_left hW, Nat.lt_of_mul_lt_mul_left hV, hw, hc⟩

/-- Every collision has a reduced numerator strictly below √B. The
middle entries may be equal. We return their sorted order to avoid a
flag recording which ratio was chosen. -/
theorem small_ratio {X U V W B : Nat} (hW : 0 < W) (hV : W < V)
    (hU : V ≤ U) (hX : U < X) (hprod : X * W = U * V) (hB : X < B) :
    ∃ p q a c : Nat, q < p ∧ 0 < q ∧ 0 < c ∧ c < a ∧ Nat.gcd p q = 1 ∧
      p * p < B ∧ X = p * a ∧ W = q * c ∧
      U = max (q * a) (p * c) ∧ V = min (q * a) (p * c) := by
  obtain ⟨p,q,a,hqp,hq,ha,hg,hx,hu⟩ := factor_ratio (by omega) hX
  obtain ⟨c,hc,hca,hw,hv⟩ := complete_ratio hW (by omega : V < X) hprod
    (by omega) ha hg hx hu
  rcases Nat.le_total p a with h | h
  · have hb : p * p < B := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left p h) (hx ▸ hB)
    exact ⟨p,q,a,c,hqp,hq,hc,hca,hg,hb,hx,hw,by omega,by omega⟩
  · obtain ⟨r,s,z,hsr,hs,hz,hg',ha',hc'⟩ := factor_ratio hc hca
    have hr : r ≤ a := ha' ▸ Nat.le_mul_of_pos_right r hz
    have hb : r * r < B := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans hr h) hr) (hx ▸ hB)
    have h1 : X = r * (p * z) := by rw [hx, ha', Nat.mul_left_comm]
    have h2 : W = s * (q * z) := by rw [hw, hc', Nat.mul_left_comm]
    have h3 : U = r * (q * z) := by rw [hu, ha', Nat.mul_left_comm]
    have h4 : V = s * (p * z) := by rw [hv, hc', Nat.mul_left_comm]
    exact ⟨r,s,p*z,q*z,hsr,hs,Nat.mul_pos hq hz,Nat.mul_lt_mul_of_pos_right hqp hz,
      hg',hb,h1,h2,by omega,by omega⟩

/-- The decoder needs no orientation bit, including for a repeated square. -/
def ratioDecode (X p q c : Nat) : Nat × Nat × Nat × Nat :=
  (X, max (q * (X / p)) (p * c), min (q * (X / p)) (p * c), q * c)

theorem ratioDecode_eq {X U V W p q a c : Nat} (hp : 0 < p)
    (hx : X = p * a) (hw : W = q * c) (hu : U = max (q * a) (p * c))
    (hv : V = min (q * a) (p * c)) : ratioDecode X p q c = (X, U, V, W) := by
  simp only [ratioDecode, hx, Nat.mul_div_cancel_left _ hp, hu, hv, hw]

end DP
