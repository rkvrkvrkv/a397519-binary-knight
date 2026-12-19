import UFibonacci
import UUnits
import URateCuts
import UTrim
import USum

/-!
For any fixed reduced ratio p/q > 1, the words occurring in a pair of this
ratio satisfy a Fibonacci bound. The shift is the order of p ± q at the
base b, hence the factor in front of the exponential is independent of k.
-/
namespace DP.Gen.Fixed

def Scales (b d e p q k c : Nat) : Prop :=
  Clean b d e k (p*c) ∧ Clean b d e k (q*c)

private theorem delay {b p q : Nat} (hb : 3 ≤ b) (hlt : q < p)
    (h : p%b = q%b ∨ b ∣ p+q) :
    ∃ (neg : Bool) (s : Nat), 0 < s ∧ 2^s ≤ p+q ∧
      b^s ∣ delta p q neg ∧ ¬b^(s+1) ∣ delta p q neg := by
  obtain ⟨neg,hdiv⟩ : ∃ n : Bool, b ∣ delta p q n := by
    rcases h with h|h
    · exact ⟨false,Shift.mod_sub_dvd h⟩
    · exact ⟨true,h⟩
  have pos : 0 < delta p q neg := by unfold delta; split <;> omega
  have le : delta p q neg ≤ p+q := by unfold delta; split <;> omega
  have B : 2 ≤ b := by omega
  have tail : delta p q neg < b^(p+q) :=
    Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left B _))
  obtain ⟨s,_,hs,hn⟩ := level_of_pos pos tail
  refine ⟨neg,s,?_,Nat.le_trans (Nat.pow_le_pow_left B s)
    (Nat.le_trans (Nat.le_of_dvd pos hs) le),hs,hn⟩
  exact Nat.pos_of_ne_zero (fun e => hn (by simpa [e] using hdiv))

private theorem base_le {u v : Nat} (hφ : u*v+v*v ≤ u*u) : v ≤ u := by
  rcases Nat.lt_or_ge u v with h|h
  · have H := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < v)
    have G := Nat.mul_le_mul_left u (Nat.le_of_lt h)
    omega
  · exact h

/-- A clean pair of ratio p/q has the form (pc,qc). This bounds its
possible scales c, uniformly in the base and the two digits. -/
theorem clean {b d e p q k u v : Nat} (hb : 3 ≤ b) (hd : d < e)
    (hq : 0 < q) (hlt : q < p) (hg : Nat.gcd p q = 1)
    (hv : 0 < v) (hφ : u*v+v*v ≤ u*u) (h2 : u ≤ 2*v) :
    ∃ T, T*v^k ≤ (p+q)*u^k ∧ Codes (Scales b d e p q k) T := by
  have hvu := base_le hφ
  have hp : 0 < p := by omega
  by_cases h : ∃ a c, Scales b d e p q k a ∧ Scales b d e p q k c ∧ c < a
  · obtain ⟨a,c,ha,hc,hca⟩ := h
    obtain ⟨pu,_,sgn⟩ := UnitRatio.reduced hb hd ha.1 ha.2 hc.1 hc.2
      (Nat.mul_lt_mul_of_pos_left hca hp) (Nat.mul_lt_mul_of_pos_left hca hq)
      (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _) hg
      (by rw [← Nat.mul_sub, ← Nat.mul_sub, Nat.mul_left_comm])
    obtain ⟨neg,s,hs,hle,hdv,hn⟩ := delay hb hlt sgn
    have H : Forced (Scales b d e p q k) (fun c => bits b e (p*c)) k s :=
      forced hb hd p q s neg pu hdv hn hlt _ (fun _ hx => hx)
    have sep : ∀ x y, Scales b d e p q k x → Scales b d e p q k y →
        Agree (fun c => bits b e (p*c)) x y k → x = y := by
      intro x y hx hy eq
      have E := (agree_iff hx.1 hy.1 (Nat.le_refl k)).mp eq
      rw [Nat.mod_eq_of_lt hx.1.1.1,Nat.mod_eq_of_lt hy.1.1.1] at E
      exact Nat.mul_left_cancel hp E
    obtain ⟨T,ht,code⟩ := fib_shifted_codes hφ h2 hs H sep
    refine ⟨T,Nat.le_of_mul_le_mul_right (Nat.le_trans ht ?_)
      (Nat.pow_pos (by omega : 0 < u)),code⟩
    rw [Nat.mul_pow,Nat.mul_comm (p+q),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hle (Nat.pow_le_pow_left hvu s))
  · refine ⟨1,Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hvu k),
      fun _ => 0, fun _ _ => Nat.zero_lt_succ _, ?_⟩
    intro x y hx hy _
    rcases Nat.lt_trichotomy x y with hxy|hxy|hxy
    · exact False.elim (h ⟨y,x,hy,hx,hxy⟩)
    · exact hxy
    · exact False.elim (h ⟨x,y,hx,hy,hxy⟩)

def Edge (words : Nat → Prop) (p q : Nat) (z : Nat × Nat) : Prop :=
  words z.1 ∧ words z.2 ∧ z.1 ≠ z.2 ∧ q*z.1 = p*z.2

private theorem forward {b d e p q k u v : Nat} (hb : 3 ≤ b) (hd : d < e)
    (hq : 0 < q) (hlt : q < p) (hg : Nat.gcd p q = 1)
    (hv : 0 < v) (hφ : u*v+v*v ≤ u*u) (h2 : u ≤ 2*v) :
    ∃ T, T*v^k ≤ (p+q)*u^k ∧ Codes (Edge (Clean b d e k) p q) T := by
  obtain ⟨T,ht,hc⟩ := clean (k:=k) hb hd hq hlt hg hv hφ h2
  refine ⟨T,ht,coded_image hc (fun c => (p*c,q*c)) ?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,_,eq⟩
  change q*x = p*y at eq
  have dvd : p ∣ x := cancel_coprime_dvd hg (by rw [eq]; exact Nat.dvd_mul_right _ _)
  obtain ⟨c,rfl⟩ := dvd
  rw [Nat.mul_left_comm] at eq
  have e := Nat.mul_left_cancel (by omega : 0 < p) eq
  subst y
  exact ⟨c,⟨hx,hy⟩,rfl⟩

private theorem both {b d e p q k u v : Nat} (hb : 3 ≤ b) (hd : d < e)
    (hp : 0 < p) (hq : 0 < q) (hg : Nat.gcd p q = 1)
    (hv : 0 < v) (hφ : u*v+v*v ≤ u*u) (h2 : u ≤ 2*v) :
    ∃ T, T*v^k ≤ (p+q)*u^k ∧ Codes (Edge (Clean b d e k) p q) T := by
  rcases Nat.lt_trichotomy q p with h|h|h
  · exact forward hb hd hq h hg hv hφ h2
  · refine ⟨0,by simp,codes_empty ?_⟩
    rintro z ⟨_,_,hne,eq⟩
    rw [h] at eq
    exact hne (Nat.mul_left_cancel hp eq)
  · obtain ⟨T,ht,hc⟩ := forward (k:=k) hb hd hp h (by rw [Nat.gcd_comm]; exact hg) hv hφ h2
    refine ⟨T,by rwa [Nat.add_comm],coded_image hc Prod.swap ?_⟩
    rintro ⟨x,y⟩ ⟨hx,hy,hne,eq⟩
    exact ⟨(y,x),⟨hy,hx,Ne.symm hne,eq.symm⟩,rfl⟩

private theorem strip {b p : Nat} (hb : 3 ≤ b) (hp : 0 < p) :
    ∃ i P : Nat, p = b^i*P ∧ P%b ≠ 0 ∧ P ∣ p := by
  have large := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=p))
    (Nat.pow_le_pow_left (by omega : 2 ≤ b) _)
  obtain ⟨i,_,⟨P,hP⟩,hn⟩ := level_of_pos hp large
  refine ⟨i,P,hP,?_,by rw [hP]; exact Nat.dvd_mul_left _ _⟩
  intro h
  obtain ⟨a,ha⟩ := Nat.dvd_iff_mod_eq_zero.mpr h
  exact hn ⟨a, by rw [hP,ha,Nat.pow_succ,Nat.mul_assoc]⟩

private theorem low {b d e k x : Nat} (h0 : 0 < d) (hd : d < e)
    (hk : 0 < k) (hx : Allowed b d e k x) : Clean b d e k x := by
  refine ⟨hx.2,?_⟩
  intro dvd
  have eq := Nat.dvd_iff_mod_eq_zero.mp dvd
  have h := hx.2.2 0 hk
  rw [Nat.pow_zero,Nat.div_one,eq] at h
  omega

/-- For the zero digit, removing trailing powers of b changes the ratio
but leaves it fixed, after removing the corresponding powers from p,q.
Cancellation of e occurs before reduction modulo b. -/
private theorem normalize {b e k p q i j P Q : Nat} (hb : 3 ≤ b) (he : 0 < e) (hk : 0 < k)
    (ep : p = b^i*P) (eq : q = b^j*Q) (hP : P%b ≠ 0) (hQ : Q%b ≠ 0)
    (z : Nat × Nat) (hz : Edge (Allowed b 0 e k) p q z) :
    ∃ t, Edge (Clean b 0 e k) P Q t ∧
      (Trim.restore b k t.1, Trim.restore b k t.2) = z := by
  obtain ⟨hx,hy,hne,h⟩ := hz
  obtain ⟨r,X,ex,cx,fx,⟨a,ea,ha⟩⟩ := Trim.invert (by omega) he hk hx
  obtain ⟨s,Y,ey,cy,fy,⟨c,ec,hc⟩⟩ := Trim.invert (by omega) he hk hy
  refine ⟨(X,Y),⟨cx,cy,?_,?_⟩,Prod.ext fx fy⟩
  · intro E
    change X = Y at E
    exact hne (fx.symm.trans ((congrArg (Trim.restore b k) E).trans fy))
  · change Q*X = P*Y
    have H : e*(b^(j+r)*(Q*a)) = e*(b^(i+s)*(P*c)) := by
      rw [ep,eq,ex,ey,ea,ec] at h
      rw [Nat.pow_add,Nat.pow_add]
      exact (show _ = b^j*Q*(b^r*(e*a)) by ac_rfl).trans
        (h.trans (by ac_rfl))
    have L : (Q*a)%b ≠ 0 := by
      rw [Nat.mul_mod,ha,Nat.mul_one,Nat.mod_mod]
      exact hQ
    have R : (P*c)%b ≠ 0 := by
      rw [Nat.mul_mod,hc,Nat.mul_one,Nat.mod_mod]
      exact hP
    have E := Trim.balance (by omega : 0 < b) L R (Nat.mul_left_cancel he H)
    rw [ea,ec,Nat.mul_left_comm Q,Nat.mul_left_comm P,E]

/-- Every reduced ratio gives at most (p+q)(u/v)^k different pairs,
also when zeros are permitted or b is composite. -/
theorem allowed {b d e p q k u v : Nat} (hb : 3 ≤ b) (hd : d < e) (hk : 0 < k)
    (hp : 0 < p) (hq : 0 < q) (hg : Nat.gcd p q = 1)
    (hv : 0 < v) (hφ : u*v+v*v ≤ u*u) (h2 : u ≤ 2*v) :
    ∃ T, T*v^k ≤ (p+q)*u^k ∧ Codes (Edge (Allowed b d e k) p q) T := by
  by_cases h : d = 0
  · subst d
    obtain ⟨i,P,ep,hP,dp⟩ := strip hb hp
    obtain ⟨j,Q,eq,hQ,dq⟩ := strip hb hq
    have g : Nat.gcd P Q = 1 := Nat.eq_one_of_dvd_one (hg ▸ Nat.dvd_gcd
      (Nat.dvd_trans (Nat.gcd_dvd_left P Q) dp) (Nat.dvd_trans (Nat.gcd_dvd_right P Q) dq))
    obtain ⟨T,ht,hc⟩ := both (k:=k) hb hd (Nat.pos_of_dvd_of_pos dp hp)
      (Nat.pos_of_dvd_of_pos dq hq) g hv hφ h2
    have le := Nat.add_le_add (Nat.le_of_dvd hp dp) (Nat.le_of_dvd hq dq)
    exact ⟨T,Nat.le_trans ht (Nat.mul_le_mul_right _ le),
      coded_image hc _ (normalize hb hd hk ep eq hP hQ)⟩
  · obtain ⟨T,ht,hc⟩ := both (k:=k) hb hd hp hq hg hv hφ h2
    refine ⟨T,ht,coded_image hc id ?_⟩
    rintro z ⟨hx,hy,rest⟩
    exact ⟨z,⟨low (by omega) hd hk hx,low (by omega) hd hk hy,rest⟩,rfl⟩

end DP.Gen.Fixed
