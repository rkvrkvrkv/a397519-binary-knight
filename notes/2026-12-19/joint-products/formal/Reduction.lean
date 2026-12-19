import Row
import Encode
import Asymptotic

/-!
Sorting the equal products and choosing the smaller numerator costs no
extra orientation bit.  The decoder in Ratio recovers the sorted pairs.
-/

namespace DP

theorem word_codes (k : Nat) : Codes (Word k) (2^k) := by
  obtain ⟨f,hf,hi⟩ := bit_prefix (Word k) bits k
  refine ⟨f,hf,?_⟩
  intro x y hx hy e
  have E := (agree_iff hx hy (Nat.le_refl k)).mp (hi _ _ hx hy e)
  rwa [Nat.mod_eq_of_lt hx.1,Nat.mod_eq_of_lt hy.1] at E

/-- Width of a positive base-four integer below the square-root cutoff. -/
theorem width {p k : Nat} (hp : 0 < p) (h : p*p < 4^k) :
    ∃ n : Nat, 1 ≤ n ∧ 2*n ≤ k+1 ∧ 4^(n-1) ≤ p ∧ p < 4^n := by
  have hkp : p < 4^k := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right p hp) h
  obtain ⟨t,ht,htp,hm⟩ := cap_max (fun i => 4^i ≤ p) (by simpa) k
  have tt : t+t < k := by
    have e : 4^(t+t) < 4^k := by
      rw [Nat.pow_add]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul htp htp) h
    exact Nat.lt_of_not_ge (fun hg => Nat.not_le_of_lt e (Nat.pow_le_pow_right (by decide) hg))
  exact ⟨t+1,by omega,by omega,htp,Nat.lt_of_not_ge
    (fun h' => Nat.not_succ_le_self t (hm (t+1) (by omega) h'))⟩

theorem witness {k : Nat} (hk : 0 < k) (r) (h : Collision k r) :
    ∃ X, Word k X ∧ ∃ p, (p ∣ X ∧ 0 < p ∧ p*p < 4^k) ∧
      ∃ z, Row k p (X/p) z ∧ ratioDecode X p z.1 z.2 = r := by
  rcases r with ⟨X,U,V,W⟩
  change Word k X ∧ Word k U ∧ Word k V ∧ Word k W ∧ W < V ∧ V ≤ U ∧
    U < X ∧ X*W = U*V at h
  obtain ⟨wx,wu,wv,ww,hwv,hvu,hux,he⟩ := h
  obtain ⟨p,q,a,c,hqp,hq,hc,hca,hg,hp2,hx,hw,hu,hv⟩ :=
    small_ratio (pos_of_word hk ww) hwv hvu hux he wx.1
  have hp : 0 < p := by omega
  have e := ratioDecode_eq hp hx hw hu hv
  refine ⟨X,wx,p,⟨⟨a,hx⟩,hp,hp2⟩,(q,c),?_,e⟩
  rw [hx,Nat.mul_div_cancel_left _ hp]
  rw [hx] at wx
  rw [hw] at ww
  have wl : Word k (q*a) := by
    rcases Nat.le_total (p*c) (q*a) with hl | hl
    · rwa [← show U=q*a from by omega]
    · rwa [← show V=q*a from by omega]
  have wr : Word k (p*c) := by
    rcases Nat.le_total (p*c) (q*a) with hl | hl
    · rwa [← show V=p*c from by omega]
    · rwa [← show U=p*c from by omega]
  obtain ⟨po,qo⟩ := pq_unit hk hp hq hca wx wr wl ww hg
  have ap : a%2=c%2 :=
    factor_kind hk (by omega) hc hqp (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm])
      (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm])
  exact ⟨hq,hqp,hc,hca,po,qo,ap,wx,wl,wr,ww⟩

theorem combine {k T L : Nat} (hk : 0 < k)
    (divs : ∀ X, Word k X → Codes (fun p => p ∣ X) T)
    (rows : ∀ p a, 0 < p → p*p < 4^k → Codes (Row k p a) L) :
    Codes (Collision k) (2^k * (T * L)) := by
  let F (X p : Nat) (r : Nat × Nat × Nat × Nat) :=
    ∃ z, Row k p (X/p) z ∧ ratioDecode X p z.1 z.2 = r
  let G (X : Nat) (r : Nat × Nat × Nat × Nat) :=
    ∃ p, (p ∣ X ∧ 0 < p ∧ p*p < 4^k) ∧ F X p r
  refine codes_union (F:=G) (word_codes k) ?_ (witness hk)
  intro X hx
  have hc : Codes (fun p => p ∣ X ∧ 0 < p ∧ p*p < 4^k) T := by
    obtain ⟨f,hf,hi⟩ := divs X hx
    exact ⟨f,fun x h => hf x h.1,fun x y h e => hi x y h.1 e.1⟩
  refine codes_union (F:=F X) hc ?_ (fun _ h => h)
  intro p h
  exact coded_image (rows p (X/p) h.2.1 h.2.2)
    (fun z => ratioDecode X p z.1 z.2) (fun _ h => h)

theorem div_uniform (D : Nat) (hd : 0 < D) :
    ∃ C : Nat, ∀ k : Nat, 0 < k → ∃ T : Nat, T^D ≤ C*4^k ∧
      ∀ X, Word k X → Codes (fun p => p ∣ X) T := by
  obtain ⟨C,h⟩ := divisor_bound D
  refine ⟨C,?_⟩
  intro k hk
  obtain ⟨T,ht,hm⟩ := cap (fun t => t^D ≤ C*4^k) (by simp [Nat.zero_pow hd])
    (C*4^k) (by
      intro t ht
      by_cases hp : 0 < t
      · exact Nat.le_trans (by simpa using Nat.pow_le_pow_right hp (show 1 ≤ D by omega)) ht
      · omega)
  refine ⟨T,ht,?_⟩
  intro X hx
  obtain ⟨t,ht,hf⟩ := h X (pos_of_word hk hx)
  exact codes_le (M:=t) hf (hm t (Nat.le_trans ht
    (Nat.mul_le_mul_left C (Nat.le_of_lt hx.1))))

end DP
