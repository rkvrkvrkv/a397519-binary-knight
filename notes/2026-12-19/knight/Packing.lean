import Neighbours

/-!
# An explicit finite delay for powers

Among M=2^K values below M, exactly 3M/4−2 attack column 1 two
turns later. Their shifted indices must avoid the M/2 indices of values
whose bit 1 vanishes, including 0 and 1 already used on turns 0 and 1.
For every hit at K ≥ 4, both sets of indices lie strictly before the hit.
-/
namespace Knight.Shield

private def src (i : Nat) : Nat :=
  i/6 * 8 + (if i%6 < 2 then 2*(i%6)+1 else 2*(i%6-2))

private def dst (i : Nat) : Nat := i/2 * 4 + i%2

private theorem src_inj {i j : Nat} (h : src i = src j) : i = j := by
  unfold src at h
  split at h <;> split at h <;> omega

private theorem dst_inj {i j : Nat} (h : dst i = dst j) : i = j := by
  unfold dst at h
  omega

private theorem src_attack (i : Nat) (hi : 2 ≤ i) :
    ZeroBit (src i) 0 ∨ ZeroBit (src i) 2 := by
  by_cases e : i%6 < 2
  · have hv : 2^2 ≤ src i := by unfold src; rw [if_pos e]; omega
    refine .inr ⟨(Nat.le_log2 (by omega : src i ≠ 0)).mpr hv, ?_⟩
    rw [bitFormula,decide_eq_false_iff_not]
    unfold src
    rw [if_pos e]
    omega
  · refine .inl ⟨Nat.zero_le _,?_⟩
    rw [bitFormula,decide_eq_false_iff_not]
    unfold src
    rw [if_neg e]
    omega

private theorem dst_zero (i : Nat) (hi : 2 ≤ dst i) : ZeroBit (dst i) 1 := by
  refine ⟨(Nat.le_log2 (by omega : dst i ≠ 0)).mpr hi, ?_⟩
  rw [bitFormula,decide_eq_false_iff_not]
  unfold dst
  omega

variable {a : Nat → Nat} {n K : Nat}

private theorem after_two (g : Greedy a) (t : Nat) : 2 ≤ a (t+2) := by
  have ha : a 0 = 0 := Nat.eq_zero_of_le_zero ((g 0).2 0
    ⟨fun _ h => by omega,fun _ h => by omega⟩)
  have ne : a (t+2) ≠ 0 := fun h => by have := distinct g (h.trans ha.symm); omega
  by_cases e : a (t+2) = 1
  · have h := clean_time g (n:=t+2) (by
      intro i z
      rw [e] at z
      exact Nat.not_lt_zero i ((power_zero_iff (K:=0) i).mp z))
    omega
  · omega

private theorem block_dst (g : Greedy a) {t i j : Nat} (hi : 2 ≤ i)
    (e : a t = src i) (f : a (t+2) = dst j) : False := by
  have hd := after_two g t
  rw [f] at hd
  have hz : ZeroBit (a (t+2)) 1 := f.symm ▸ dst_zero j hd
  rcases src_attack i hi with h | h
  · exact legal g hz t (by omega) 0 (e.symm ▸ h) (.inr ⟨rfl,rfl⟩)
  · exact legal g hz t (by omega) 2 (e.symm ▸ h) (.inr ⟨rfl,rfl⟩)

private def Place (a : Nat → Nat) (B i t : Nat) : Prop :=
  (i < 4*B ∧ a t = dst i) ∨
  (4*B ≤ i ∧ ∃ r, t = r+2 ∧ a r = src (i-4*B+2))

private theorem place_inj (g : Greedy a) (B i j t : Nat) (x : Place a B i t)
    (y : Place a B j t) : i = j := by
  rcases x with ⟨-,e⟩ | ⟨hi,r,rfl,e⟩ <;> rcases y with ⟨-,f⟩ | ⟨hj,s,hs,f⟩
  · exact dst_inj (e.symm.trans f)
  · rw [hs] at e
    exact (block_dst g (by omega) f e).elim
  · exact (block_dst g (by omega) e f).elim
  · rw [show s = r by omega] at f
    have := src_inj (e.symm.trans f)
    omega

private theorem place_exists (g : Greedy a) (hk : 4 ≤ K) (h : Pattern K (a n))
    (B : Nat) (he : 8*B = 2^K) (i : Nat) (hi : i < 10*B-2) :
    ∃ t, t < n ∧ True ∧ Place a B i t := by
  by_cases small : i < 4*B
  · have hd : dst i < 2^K := by unfold dst; omega
    obtain ⟨t,ht,et⟩ := smaller_earlier g h (by omega) hd
    exact ⟨t,ht,trivial,.inl ⟨small,et⟩⟩
  · let j := i-4*B+2
    have hj : 2 ≤ j := by unfold j; omega
    have hs : src j < 2^K := by unfold src j; split <;> omega
    obtain ⟨r,hr,er⟩ := smaller_earlier g h (by omega) hs
    have hn1 : r ≠ n-1 := by
      intro eq
      rw [eq] at er
      have clear := (clear_predecessors g hk h).2
      rw [er] at clear
      rcases src_attack j hj with z | z
      · exact clear 0 (by omega) z
      · exact clear 2 (by omega) z
    have hn2 : n ≠ r+2 := by
      intro eq
      have hz := h.1 1 (by decide) (by decide)
      rw [eq] at hz
      rcases src_attack j hj with z | z
      · exact legal g hz r (by omega) 0 (er.symm ▸ z) (.inr ⟨rfl,rfl⟩)
      · exact legal g hz r (by omega) 2 (er.symm ▸ z) (.inr ⟨rfl,rfl⟩)
    exact ⟨r+2,by omega,trivial,.inr ⟨by omega,r,rfl,er⟩⟩

theorem packed_index (g : Greedy a) (hk : 4 ≤ K) (h : Pattern K (a n)) :
    5 * 2^(K-2) - 2 ≤ n := by
  let B := 2^(K-3)
  have he : 8*B = 2^K := by
    change 2^3 * 2^(K-3) = 2^K
    rw [←Nat.pow_add, show 3+(K-3) = K by omega]
  have bd := count_le (fun _ => True) (fun _ => True) (Place a B) (10*B-2) n
    (fun i hi _ => place_exists g hk h B he i hi)
    (place_inj g B)
  rw [all_count,all_count] at bd
  have hb : 2^(K-2) = B*2 := by
    unfold B
    rw [←Nat.pow_succ, show (K-3).succ = K-2 by omega]
  omega

theorem power_index (g : Greedy a) (hk : 4 ≤ K) (e : a n = 2^K) :
    5 * 2^(K-2) - 2 ≤ n :=
  packed_index g hk (e.symm ▸ power_pattern hk)

theorem shannon_power_index (hk : 4 ≤ K) (e : shannon n = 2^K) :
    5 * 2^(K-2) - 2 ≤ n := power_index shannon_greedy hk e

/-- Absence of displayed zeros could in principle be explained by short
all-ones strings. The packing estimate rules these out in both rows. -/
theorem predecessor_lower (g : Greedy a) (hk : 4 ≤ K) (h : Pattern K (a n)) :
    2^(K+1)-1 ≤ a (n-2) ∧ 2^(K+2)-1 ≤ a (n-1) := by
  obtain ⟨hu,hv⟩ := clear_predecessors g hk h
  have large := packed_index g hk h
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ K-2)
  have he : 4 * 2^(K-2) = 2^K := by
    change 2^2 * 2^(K-2) = 2^K
    rw [←Nat.pow_add, show 2+(K-2)=K by omega]
  have h2 : 2^(K+1)-1 ≤ a (n-2) := by
    rcases clear_dichotomy g hu with hbig | ⟨hl,ht,-⟩
    · exact hbig
    · omega
  refine ⟨h2,?_⟩
  rcases clear_dichotomy g hv with hbig | ⟨hl,-,ht⟩
  · exact hbig
  · have := ht (n-2) (by omega)
    omega

theorem power_predecessors (g : Greedy a) (hk : 4 ≤ K) (e : a n = 2^K) :
    Ones (a (n-2)) (K+1) ∧ Ones (a (n-1)) (K+2) := by
  have h : Pattern K (a n) := e.symm ▸ power_pattern (by omega)
  obtain ⟨hu,hv⟩ := clear_predecessors g (by omega) h
  obtain ⟨lu,lv⟩ := predecessor_lower g hk h
  exact ⟨suffix_of_clear hu lu, suffix_of_clear hv lv⟩

end Knight.Shield

#print axioms Knight.Shield.packed_index
#print axioms Knight.Shield.power_index
#print axioms Knight.Shield.shannon_power_index
#print axioms Knight.Shield.predecessor_lower
#print axioms Knight.Shield.power_predecessors
