import SingleZero

/-!
# Finite witnesses for A397519

The isolated-gap condition and the proposed half-line incidence lemma
come from @mohui666, Left to Solve pull request #263699, 12 December 2026,
reductions/oeis-a397519.R1.H1.R2.lean. We prove the incidence lemma,
then work directly with the definitions of Knight in SingleZero.lean.
The proofs of the exact first-hit identity and the adjacent suffix
criterion use no unproved hypotheses about the trajectory.

Kirill Romashov research project, December 2026. ChatGPT developed
these arguments and this Lean implementation.
-/

namespace Knight.Shield

/-- A potential attacker of a site below K also attacks some member of Z. -/
def Covers (Z : Nat → Prop) (K d : Nat) : Prop :=
  ∀ j, j < K → ∀ i, gap i j = d → ∃ u, Z u ∧ gap i u = d

/-- The arithmetic content of the H2 proposed by @mohui666, for
arbitrary predicates on the nonnegative integers. -/
theorem geometry (Z : Nat → Prop) (K d : Nat) (hd : 0 < d) :
    Covers Z K d ↔
      (∀ j, j < K → d ≤ j → j < 2*d → Z j) ∧
      (∀ j, j < K → Z j ∨ Z (j+2*d)) := by
  constructor
  · intro h
    constructor
    · intro j hj lo hi
      obtain ⟨u, hu, e⟩ := h j hj (j-d) (by unfold gap; omega)
      have eq : u = j := by unfold gap at e; omega
      exact eq ▸ hu
    · intro j hj
      obtain ⟨u, hu, e⟩ := h j hj (j+d) (by unfold gap; omega)
      rcases (show u = j ∨ u = j+2*d by unfold gap at e; omega) with eq | eq
      · exact .inl (eq ▸ hu)
      · exact .inr (eq ▸ hu)
  · rintro ⟨edge, pairs⟩ j hj i e
    unfold gap at e
    rcases (show i = j+d ∨ j = i+d by omega) with eq | eq
    · rcases pairs j hj with h | h
      · exact ⟨j,h,e⟩
      · exact ⟨j+2*d,h,by unfold gap; omega⟩
    · by_cases hi : j < 2*d
      · exact ⟨j,edge j hj (by omega) hi,e⟩
      rcases pairs (j-2*d) (by omega) with h | h
      · exact ⟨j-2*d,h,by unfold gap; omega⟩
      · rw [show j-2*d+2*d = j by omega] at h
        exact ⟨j,h,e⟩

/-- The three near-edge positions are independent of the requested width,
as in H1 of the proposed reduction. No leading zero cells are allowed. -/
def Pattern (K v : Nat) : Prop :=
  (∀ j, 1 ≤ j → j ≤ 3 → ZeroBit v j) ∧
  (∀ j, j < K → ZeroBit v j ∨ ZeroBit v (j+2)) ∧
  (∀ j, j < K → ZeroBit v j ∨ ZeroBit v (j+4))

variable {a : Nat → Nat} {n K v : Nat}

theorem pattern_covers (h : Pattern K v) :
    Covers (ZeroBit v) K 1 ∧ Covers (ZeroBit v) K 2 := by
  exact ⟨(geometry _ _ _ (by decide : 0 < 1)).mpr
           ⟨fun j _ hl hu => h.1 j hl (by omega), h.2.1⟩,
         (geometry _ _ _ (by decide : 0 < 2)).mpr
           ⟨fun j _ hl hu => h.1 j (by omega) (by omega), h.2.2⟩⟩

theorem covers_iff_pattern (hk : 4 ≤ K) :
    (Covers (ZeroBit v) K 1 ∧ Covers (ZeroBit v) K 2) ↔ Pattern K v := by
  refine ⟨?_, pattern_covers⟩
  rintro ⟨h1,h2⟩
  obtain ⟨left,near⟩ := (geometry _ _ _ (by decide : 0 < 1)).mp h1
  obtain ⟨right,far⟩ := (geometry _ _ _ (by decide : 0 < 2)).mp h2
  refine ⟨?_,near,far⟩
  intro j hj hi
  by_cases e : j = 1
  · exact left j (by omega) hj (by omega)
  · exact right j (by omega) (by omega) (by omega)

theorem free_prefix (g : Greedy a) (h : Pattern K (a n)) :
    ∀ j, j < K → Free a n j := by
  obtain ⟨c1,c2⟩ := pattern_covers h
  intro j hj r hr i z atk
  rcases atk with ⟨e,d⟩ | ⟨e,d⟩
  · obtain ⟨u, hu, du⟩ := c2 j hj i d
    exact legal g hu r hr i z (.inl ⟨e,du⟩)
  · obtain ⟨u, hu, du⟩ := c1 j hj i d
    exact legal g hu r hr i z (.inr ⟨e,du⟩)

theorem nz_zero_below_top {i : Nat} (hv : v ≠ 0) (hz : ZeroBit v i) : i < v.log2 := by
  have hi := hz.1
  by_cases he : i = v.log2
  · subst i
    have low := Nat.log2_self_le hv
    have high := Nat.lt_log2_self (n:=v)
    rw [Nat.pow_succ] at high
    have bd : 0 < 2^v.log2 := Nat.two_pow_pos _
    have hq : v / 2^v.log2 = 1 := by
      have ql := (Nat.le_div_iff_mul_le bd).mpr
        (show 1 * 2^v.log2 ≤ v by omega)
      have qu := (Nat.div_lt_iff_lt_mul bd).mpr
        (show v < 2 * 2^v.log2 by omega)
      omega
    have no := hz.2
    rw [bitFormula, hq] at no
    contradiction
  · omega

/-- The last near pair forces a displayed zero at or above K−1.
Its presence strictly below the leading one forces v ≥ 2^K. -/
theorem pattern_height (h : Pattern K v) : 2^K ≤ v := by
  have hv : v ≠ 0 := by
    intro e
    have hz := (h.1 1 (by decide) (by decide)).1
    rw [e,Nat.log2_zero] at hz
    omega
  apply (Nat.le_log2 hv).mp
  by_cases hk : K = 0
  · omega
  rcases h.2.1 (K-1) (by omega) with hz | hz <;>
    have := nz_zero_below_top hv hz <;> omega

theorem power_zero_iff (j : Nat) : ZeroBit (2^K) j ↔ j < K := by
  simp only [ZeroBit, Nat.log2_two_pow, Nat.testBit_two_pow, decide_eq_false_iff_not]
  omega

theorem power_pattern (hk : 4 ≤ K) : Pattern K (2^K) := by
  exact ⟨fun j _ hj => (power_zero_iff j).mpr (by omega : j < K),
    fun j hj => .inl ((power_zero_iff j).mpr hj),
    fun j hj => .inl ((power_zero_iff j).mpr hj)⟩

theorem smaller_earlier (g : Greedy a) (h : Pattern K (a n)) (hk : 0 < K)
    (hv : v < 2^K) : ∃ t, t < n ∧ a t = v := by
  apply earlier g (Nat.lt_of_lt_of_le hv (pattern_height h))
  intro j hz
  apply free_prefix g h
  have hj := hz.1
  by_cases h0 : v = 0
  · rw [h0,Nat.log2_zero] at hj
    omega
  · exact Nat.lt_of_le_of_lt hj ((Nat.log2_lt h0).mpr hv)

theorem power_by_witness (g : Greedy a) (h : Pattern K (a n)) :
    ∃ t, t ≤ n ∧ a t = 2^K := by
  by_cases eq : a n = 2^K
  · exact ⟨n, Nat.le_refl _, eq⟩
  have hlt : 2^K < a n := Nat.lt_of_le_of_ne (pattern_height h) (Ne.symm eq)
  obtain ⟨t,ht,he⟩ := earlier g hlt
    (fun j hz => free_prefix g h j ((power_zero_iff j).mp hz))
  exact ⟨t,Nat.le_of_lt ht,he⟩

/-- Finite first-hit identity. A search for the first pattern succeeds
precisely on the row containing 2^K, never sooner. -/
theorem first_iff_power (g : Greedy a) (hk : 4 ≤ K) :
    (Pattern K (a n) ∧ ∀ t, t < n → ¬ Pattern K (a t)) ↔ a n = 2^K := by
  constructor
  · rintro ⟨h,minimal⟩
    obtain ⟨t,ht,he⟩ := power_by_witness g h
    by_cases htn : t < n
    · exact (minimal t htn (he.symm ▸ power_pattern hk)).elim
    · rwa [show n=t by omega]
  · intro e
    refine ⟨e.symm ▸ power_pattern hk, ?_⟩
    intro t ht pat
    obtain ⟨r,hr,er⟩ := power_by_witness g pat
    have := distinct g (er.trans e.symm)
    omega

theorem all_count (N : Nat) : count (fun _ => True) N = N := by
  induction N with
  | zero => rfl
  | succ n ih => simp [count, ih]

theorem index_bound (g : Greedy a) (h : Pattern K (a n)) (hk : 0 < K) : 2^K ≤ n := by
  have bd := count_le (fun _ => True) (fun _ => True) (fun v t => a t = v) (2^K) n
    (fun v hv _ => by
      obtain ⟨t,ht,he⟩ := smaller_earlier g h hk hv
      exact ⟨t,ht,trivial,he⟩)
    (fun _ _ _ he he' => he.symm.trans he')
  rwa [all_count, all_count] at bd

/-- The remaining arithmetic hypothesis proposed by @mohui666. -/
def Witnesses (a : Nat → Nat) : Prop := ∀ K, ∃ n, Pattern K (a n)

/-- H1 of the parent reduction, expressed with Knight.Free. -/
def Windows (a : Nat → Nat) : Prop :=
  ∀ K T, ∃ n, T ≤ n ∧ ∀ j, ZeroBit (2^K) j → Free a n j

def Full (a : Nat → Nat) : Prop := ∀ v, ∃ n, a n = v

theorem witnesses_windows (g : Greedy a) (w : Witnesses a) : Windows a := by
  intro K T
  obtain ⟨n,h⟩ := w (K+T+1)
  have bd := index_bound g h (by omega)
  have := Nat.lt_two_pow_self (n:=K+T+1)
  exact ⟨n,by omega,fun j hj => free_prefix g h j (by have := (power_zero_iff j).mp hj; omega)⟩

theorem full_of_windows (g : Greedy a) (w : Windows a) : Full a := by
  intro v
  apply occursWhenFree g
  intro T
  obtain ⟨n,hn,h⟩ := w (v.log2+1) T
  exact ⟨n,hn,fun j hz => h j ((power_zero_iff j).mpr (Nat.lt_succ_of_le hz.1))⟩

theorem witnesses_of_full (f : Full a) : Witnesses a := by
  intro K
  obtain ⟨n,he⟩ := f (2^(K+4))
  refine ⟨n,?_⟩
  rw [he]
  have z : ∀ j, j < K+4 → ZeroBit (2^(K+4)) j := fun j hj => (power_zero_iff _).mpr hj
  exact ⟨fun j _ hj => z j (by omega), fun j hj => .inl (z j (by omega)),
         fun j hj => .inl (z j (by omega))⟩

theorem windows_iff (g : Greedy a) : Witnesses a ↔ Windows a :=
  ⟨witnesses_windows g, fun w => witnesses_of_full (full_of_windows g w)⟩

theorem witnesses_iff (g : Greedy a) : Witnesses a ↔ Full a :=
  ⟨fun w => full_of_windows g (witnesses_windows g w), witnesses_of_full⟩

end Knight.Shield

#print axioms Knight.Shield.geometry
#print axioms Knight.Shield.first_iff_power
#print axioms Knight.Shield.index_bound
#print axioms Knight.Shield.windows_iff
#print axioms Knight.Shield.witnesses_iff
