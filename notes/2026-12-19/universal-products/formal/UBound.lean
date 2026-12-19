import UPrefix
import UTail
import UUnits
import USum
import UTrim
import UTau
import UCount

/-!
The uniform finite estimate. The sign costs at most two and the sum
over all positive delays is bounded by an absolute geometric factor.
The same bound survives stripping zeros and restoring the original words.
-/
namespace DP.Gen

theorem word_codes {b d e k : Nat} : Codes (Clean b d e k) (2^k) := by
  obtain ⟨f,hf,hi⟩ := bit_prefix (Clean b d e k) (bits b e) k
  refine ⟨f,hf,?_⟩
  intro x y hx hy eq
  have E := (agree_iff hx hy (Nat.le_refl k)).mp (hi _ _ hx hy eq)
  rwa [Nat.mod_eq_of_lt hx.1.1,Nat.mod_eq_of_lt hy.1.1] at E

theorem width {b p k : Nat} (hb : 3 ≤ b) (hp : 0 < p) (h : p*p < b^k) :
    ∃ n : Nat, 1 ≤ n ∧ 2*n ≤ k+1 ∧ b^(n-1) ≤ p ∧ p < b^n := by
  have hkp : p < b^k := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right p hp) h
  obtain ⟨t,_,htp,hm⟩ := cap_max (fun i => b^i ≤ p) (by simpa) k
  have tt : t+t < k := by
    have e : b^(t+t) < b^k := by
      rw [Nat.pow_add]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul htp htp) h
    exact Nat.lt_of_not_ge (fun hg => Nat.not_le_of_lt e (Nat.pow_le_pow_right (by omega) hg))
  exact ⟨t+1,by omega,by omega,htp,Nat.lt_of_not_ge
    (fun h' => Nat.not_succ_le_self t (hm (t+1) (by omega) h'))⟩

theorem delay {b d e k p a n : Nat} {z : Nat × Nat} (hb : 3 ≤ b)
    (h : Row b d e k p a z) (hp : p < b^n) :
    ∃ neg : Bool, ∃ s, 0 < s ∧ s ≤ n ∧ b^s ∣ delta p z.1 neg ∧
        ¬ b^(s+1) ∣ delta p z.1 neg := by
  have lt := h.qlt
  have bound : p + z.1 < b^(n+1) := by
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul_left (b^n) hb
    omega
  suffices H : ∀ neg, b ∣ delta p z.1 neg → ∃ s, 0 < s ∧ s ≤ n ∧
      b^s ∣ delta p z.1 neg ∧ ¬b^(s+1) ∣ delta p z.1 neg by
    rcases h.sign with hg | hg
    · exact ⟨false,H false (Corner.mod_sub_dvd hg)⟩
    · exact ⟨true,H true hg⟩
  intro neg dv
  have hv : 0 < delta p z.1 neg ∧ delta p z.1 neg < b^(n+1) := by
    unfold delta; split <;> omega
  obtain ⟨s,hs,hsd,hnd⟩ := level_of_pos hv.1 hv.2
  exact ⟨s,Nat.pos_of_ne_zero (fun es => hnd (by simpa [es])),by omega,hsd,hnd⟩

theorem stratum {b d e k p a s n : Nat} {S : Nat × Nat → Prop} {neg : Bool}
    (hb : 3 ≤ b) (hd : d < e) (he : e < b) (hk : 0 < k)
    (hs : 0 < s) (hsn : s ≤ n) (hn : 2*n ≤ k+1)
    (hl : b^(n-1) ≤ p) (hp : p < b^n)
    (hS : ∀ z, S z → Row b d e k p a z)
    (dv : ∀ z, S z → b^s ∣ delta p z.1 neg)
    (nd : ∀ z, S z → ¬ b^(s+1) ∣ delta p z.1 neg) :
    ∃ L, Codes S L ∧ L*L*27^s ≤ 3^(k+1)*16^s := by
  obtain ⟨f,hf,hi⟩ := joint_prefix hb hd he hs hsn hp hS dv
  obtain ⟨T,ht,htm⟩ := sq_cap (3^(k+1-2*n)*4^s) (3^s) (Nat.pow_pos (by decide))
  refine ⟨_,?_,prefix_size hsn (by omega : n+n ≤ k+1) ht⟩
  refine codes_fibres f hf (interval_codes _) ?_
  intro r _
  by_cases has : ∃ z, S z ∧ f z = r
  · obtain ⟨z,hz,hr⟩ := has
    let H (c : Nat) := S (z.1,c) ∧ f (z.1,c) = r
    have Hs : ∀ c, H c → Row b d e k p a (z.1,c) := fun c h => hS _ h.1
    have pref : ∀ c t, H c → H t → Agree (bits b e) (p*c) (p*t) n :=
      fun c t h j => (hi _ _ h.1 j.1 (h.2.trans j.2.symm)).2
    obtain ⟨m,hm,cf⟩ := tail_codes hb hd he hk hs (dv z hz) (nd z hz) hn (by omega) hl H Hs pref
    refine coded_image (codes_le cf (htm m hm)) (fun c => (z.1,c)) ?_
    intro x hx
    have ex : (z.1,x.2) = x := Prod.ext (hi _ _ hz hx.1 (hr.trans hx.2.symm)).1 rfl
    exact ⟨x.2,by unfold H; rw [ex]; exact hx,ex⟩
  · exact codes_empty (fun z hz => has ⟨z,hz⟩)

theorem row_codes {b d e k p a L : Nat} (hb : 3 ≤ b) (hd : d < e)
    (he : e < b) (hk : 0 < k) (hp : 0 < p) (h : p*p < b^k)
    (hL : ∀ u, u*u ≤ 12*3^(k+1) → u ≤ L) :
    Codes (Row b d e k p a) (2*L) := by
  obtain ⟨n,_,hn,hl,hu⟩ := width hb hp h
  let F (neg : Bool) (s : Nat) (z : Nat × Nat) :=
    Row b d e k p a z ∧ b^s ∣ delta p z.1 neg ∧ ¬b^(s+1) ∣ delta p z.1 neg
  let G (neg : Bool) (z : Nat × Nat) := ∃ s, 0 < s ∧ s ≤ n ∧ F neg s z
  have one (neg : Bool) : Codes (G neg) L := by
    obtain ⟨l,hc,hm⟩ := series_codes12 (n:=n) (S:=G neg) (F:=F neg) (M:=3^(k+1))
      (fun _ hz => hz) (fun s hs hsn =>
      stratum (neg:=neg) (p:=p) (a:=a) hb hd he hk hs hsn hn hl hu
        (fun _ w => w.1) (fun _ w => w.2.1) (fun _ w => w.2.2))
    exact codes_le hc (hL l hm)
  rw [Nat.two_mul]
  refine Series.join (one false) (one true) ?_
  intro z hz
  obtain ⟨neg,s,hs,hsn,dv,nd⟩ := delay hb hz hu
  cases neg
  · exact Or.inl ⟨s,hs,hsn,hz,dv,nd⟩
  · exact Or.inr ⟨s,hs,hsn,hz,dv,nd⟩

theorem combine {b d e k L : Nat} (hb : 3 ≤ b) (hd : d < e) (he : e < b)
    (hk : 0 < k) (rows : ∀ p a, 0 < p → p*p < b^k → Codes (Row b d e k p a) L) :
    Codes (CleanCollision b d e k) (2^k * (maxTau (b^k) * L)) := by
  let F (X p : Nat) (r : Nat × Nat × Nat × Nat) :=
    ∃ z, Row b d e k p (X/p) z ∧ ratioDecode X p z.1 z.2 = r
  let G (X : Nat) (r : Nat × Nat × Nat × Nat) :=
    ∃ p, (p ∣ X ∧ 0 < p ∧ p*p < b^k) ∧ F X p r
  refine codes_union (F:=G) word_codes ?_ (witness hb hd he hk)
  intro X hx
  have hc : Codes (fun p => p ∣ X ∧ 0 < p ∧ p*p < b^k) (maxTau (b^k)) := by
    have pos : 0 < X := Nat.pos_of_ne_zero (fun h => hx.2 (by rw [h]; exact Nat.dvd_zero _))
    obtain ⟨f,hf,hi⟩ := tau_codes pos hx.1.1
    exact ⟨f,fun x h => hf x h.1,fun x y h e => hi x y h.1 e.1⟩
  refine codes_union (F:=F X) hc ?_ (fun _ h => h)
  intro p h
  exact coded_image (rows p (X/p) h.2.1 h.2.2)
    (fun z => ratioDecode X p z.1 z.2) (fun _ h => h)

/-- Explicit C_k ≤ 12 T_k (2√3)^k, stated after squaring. -/
theorem collision_finite {b d e k : Nat} (hb : 3 ≤ b) (hd : d < e) (he : e < b)
    (hk : 0 < k) :
    (collisionCount b d e k)^2 ≤ 144 * (maxTau (b^k))^2 * 12^k := by
  obtain ⟨L,hL,hmax⟩ := sq_cap (12*3^(k+1)) 1 (by decide)
  simp only [Nat.mul_one] at hL hmax
  have rows := fun p a h g => row_codes (a:=a) (k:=k) (p:=p) hb hd he hk h g hmax
  have cc := untrim_codes hb hd he hk (combine hb hd he hk rows)
  have h2 : (2^k)^2 = 4^k := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  calc
    _ ≤ _ := Nat.pow_le_pow_left (count_le_codes hk (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he cc) 2
    _ = 4^k * (maxTau (b^k))^2 * 4 * (L*L) := by
      simp only [Nat.mul_pow,h2,Nat.pow_two L, show 2^2=4 by decide]
      ac_rfl
    _ ≤ 4^k * (maxTau (b^k))^2 * 4 * (12*3^(k+1)) := Nat.mul_le_mul_left _ hL
    _ = _ := by
      rw [Nat.pow_succ 3 k,show (144 : Nat) = 4*12*3 by decide,
        show (12:Nat) = 4*3 by decide, Nat.mul_pow 4 3 k]
      ac_rfl

end DP.Gen
