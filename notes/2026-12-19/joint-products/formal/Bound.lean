import Reduction
import Prefix
import Tail
import Joint

/-!
The joint-prefix argument for the original digit set. We charge a
constant for the two residues, one linear factor for the delay and a
divisor factor for the reduced numerator. In the exponent the cost is
only 2√3 per position. All calculations below are over the naturals.
-/

namespace DP

theorem delay {k p a n : Nat} {z : Nat × Nat} (h : Row k p a z)
    (hp : p < 4^n) :
    ∃ s, 0 < s ∧ s ≤ n ∧ 4^s ∣ delta p z.1 (decide (p%4 ≠ z.1%4)) ∧
        ¬ 4^(s+1) ∣ delta p z.1 (decide (p%4 ≠ z.1%4)) := by
  let D := delta p z.1 (decide (p%4 ≠ z.1%4))
  have hl := h.qlt
  have po := h.podd
  have qo := h.qodd
  have hh : 0 < D ∧ D < 4^(n+1) ∧ D%4=0 := by
    dsimp [D,delta]
    rw [Nat.pow_succ]
    split <;> simp_all only [decide_eq_true_eq,ne_eq] <;> omega
  obtain ⟨s,hs,hd,hn⟩ := get_level hh.1 hh.2.1
  refine ⟨s,?_,by omega,hd,hn⟩
  by_cases e : s=0
  · subst s
    exact (hn (by simpa using Nat.dvd_iff_mod_eq_zero.mpr hh.2.2)).elim
  · omega

/-- A fixed residue pair and a fixed delay. First encode low digits of U,V
    jointly. This fixes q. The shifted tail then suffices to recover c. -/
theorem stratum {k p a s n : Nat} {S : Nat × Nat → Prop} {neg : Bool}
    (hk : 0 < k) (hs : 0 < s) (hsn : s ≤ n) (hn : 2*n ≤ k+1)
    (hl : 4^(n-1) ≤ p) (hp : p < 4^n)
    (hS : ∀ z, S z → Row k p a z)
    (hq : ∀ x y, S x → S y → x.1 % 4 = y.1 % 4)
    (hc : ∀ x y, S x → S y → x.2 % 8 = y.2 % 8)
    (hd : ∀ z, S z → 4^s ∣ delta p z.1 neg)
    (hnd : ∀ z, S z → ¬ 4^(s+1) ∣ delta p z.1 neg) :
    ∃ L, L*L ≤ 4*3^(k+1) ∧ Codes S L := by
  obtain ⟨f,hf,hi⟩ := joint_prefix hk hsn (by omega : n ≤ k) hp hS hd (joint hk hS hq hc)
  obtain ⟨T,ht,htm⟩ := sq_cap (3^(k+1-2*n)*4^s) (3^s) (Nat.pow_pos (by decide))
  refine ⟨_,prefix_size hsn (by omega : n+n ≤ k+1) ht,?_⟩
  refine codes_fibres f hf (interval_codes _) ?_
  intro b _
  by_cases he : ∃ z, S z ∧ f z = b
  · obtain ⟨z,hz,hb⟩ := he
    let H (c : Nat) := S (z.1,c) ∧ f (z.1,c) = b
    have Hs : ∀ c, H c → Row k p a (z.1,c) := fun c h => hS _ h.1
    have pref : ∀ c d, H c → H d → Agree bits (p*c) (p*d) n :=
      fun c d h j => (hi _ _ h.1 j.1 (h.2.trans j.2.symm)).2
    obtain ⟨m,hm,cf⟩ := tail_codes hs (hd z hz) (hnd z hz) hn (by omega) hl H Hs pref
    refine coded_image (codes_le cf (htm m hm)) (fun c => (z.1,c)) ?_
    intro x hx
    have ex : (z.1,x.2) = x := Prod.ext (hi _ _ hz hx.1 (hb.trans hx.2.symm)).1 rfl
    exact ⟨x.2,by unfold H; rw [ex]; exact hx,ex⟩
  · exact codes_empty (fun z hz => he ⟨z,hz⟩)

/-- The delay lives in [1,n]. The larger interval [0,k] simplifies
    the uniform bound. -/
theorem row_codes {k p a L : Nat} (hk : 0 < k) (hp : 0 < p) (h : p*p < 4^k)
    (hL : ∀ u, u*u ≤ 4*3^(k+1) → u ≤ L) :
    Codes (Row k p a) (4 * (8 * ((k+1) * L))) := by
  obtain ⟨n,_,hn,hl,hu⟩ := width hp h
  refine codes_fibres (fun z => z.1%4) (fun _ _ => Nat.mod_lt _ (by decide)) (interval_codes 4) ?_
  intro r _
  refine codes_fibres (fun z => z.2%8) (fun _ _ => Nat.mod_lt _ (by decide)) (interval_codes 8) ?_
  intro v _
  let neg := decide (p%4 ≠ r)
  let F (s : Nat) (z : Nat × Nat) :=
    ((Row k p a z ∧ z.1%4=r) ∧ z.2%8=v) ∧
    0 < s ∧ s ≤ n ∧ 4^s ∣ delta p z.1 neg ∧ ¬4^(s+1) ∣ delta p z.1 neg
  refine codes_union (F:=F) (interval_codes (k+1)) ?_ ?_
  · intro s _
    by_cases he : ∃ z, F s z
    · obtain ⟨z,hz⟩ := he
      obtain ⟨l,hb,cc⟩ := stratum (S:=F s) (neg:=neg) hk hz.2.1 hz.2.2.1 hn hl hu
        (fun _ w => w.1.1.1)
        (fun _ _ w w' => w.1.1.2.trans w'.1.1.2.symm)
        (fun _ _ w w' => w.1.2.trans w'.1.2.symm)
        (fun _ w => w.2.2.2.1) (fun _ w => w.2.2.2.2)
      exact codes_le cc (hL l hb)
    · exact codes_empty (fun x hx => he ⟨x,hx⟩)
  · intro z hz
    obtain ⟨s,hs,hsn,hd,hnd⟩ := delay hz.1.1 hu
    refine ⟨s,by omega,hz,hs,hsn,?_,?_⟩
    · unfold neg
      rw [← hz.1.2]
      exact hd
    · unfold neg
      rw [← hz.1.2]
      exact hnd

/-- B bounds the number of ordered-by-maximum collisions. The square
    bound avoids real square roots. The power D is arbitrary. -/
theorem collision_bound (D : Nat) (hd : 0 < D) :
    ∃ C : Nat, ∀ k : Nat, 0 < k → ∃ B T : Nat, Codes (Collision k) B ∧
      T^D ≤ C*4^k ∧ B^2 ≤ 12288 * (k+1)^2 * T^2 * 12^k := by
  obtain ⟨C,hC⟩ := div_uniform D hd
  refine ⟨C,?_⟩
  intro k hk
  obtain ⟨T,ht,hdiv⟩ := hC k hk
  obtain ⟨L,hL,hmax⟩ := sq_cap (4*3^(k+1)) 1 (by decide)
  simp only [Nat.mul_one] at hL hmax
  have rows := fun p a h g => row_codes (a:=a) (k:=k) (p:=p) hk h g hmax
  refine ⟨_,T,combine hk hdiv rows,ht,?_⟩
  have h2 : (2^k)^2 = 4^k := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  calc
    _ = 4^k * T^2 * (4*8)^2 * (k+1)^2 * (L*L) := by
      simp only [Nat.mul_pow,h2,Nat.pow_two L]
      ac_rfl
    _ ≤ 4^k * T^2 * (4*8)^2 * (k+1)^2 * (4*3^(k+1)) := Nat.mul_le_mul_left _ hL
    _ = _ := by
      rw [Nat.pow_succ 3 k,show (12288 : Nat) = (4*8)^2 * 4 * 3 by decide,
        show (12:Nat) = 4*3 by decide, Nat.mul_pow 4 3 k]
      ac_rfl

end DP
