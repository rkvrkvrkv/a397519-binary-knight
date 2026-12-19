import Shield

/-!
# Consecutive rows and the first hits of powers of two

A prefix of K free columns at turn n+2, for K at least four, is
equivalent to the absence of displayed zeros in the first K+1 and K+2
positions of rows n and n+1 respectively. This is a local equivalence,
including trajectories without any greedy assumption.

The greedy trajectory has unbounded runs of common trailing ones on
two adjacent numbers if and only if its range is all of Nat.
The finite results bound both predecessors of a power of two.
-/
namespace Knight.Shield

variable {a : Nat → Nat} {n K v : Nat}

def Clear (v k : Nat) : Prop := ∀ i, i < k → ¬ ZeroBit v i

def Ones (v k : Nat) : Prop := v % 2^k = 2^k-1

theorem ones_iff : Ones v K ↔ ∀ i, i < K → v.testBit i = true := by
  constructor
  · intro hm i hi
    have e := congrArg (fun x => Nat.testBit x i) hm
    simpa [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hi] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < K
    · simp [hi,h i hi]
    · simp [hi]

theorem ones_clear (h : Ones v K) : Clear v K := by
  intro i hi hz
  have ht := (ones_iff.mp h i hi).symm.trans hz.2
  contradiction

theorem clear_ones (h : Clear v K) (hv : 2^K ≤ v) : Ones v K := by
  have := Nat.two_pow_pos K
  have hk := (Nat.le_log2 (by omega : v ≠ 0)).mpr hv
  apply ones_iff.mpr
  intro i hi
  cases he : v.testBit i with
  | true => rfl
  | false => exact (h i hi ⟨by omega,he⟩).elim

theorem neighbours (hk : 4 ≤ K) :
    (∀ j, j < K → Free a (n+2) j) ↔
    Clear (a n) (K+1) ∧ Clear (a (n+1)) (K+2) := by
  constructor
  · intro h
    constructor
    · intro i hi hz
      by_cases lo : i < 1
      · exact h (i+1) (by omega) n (by omega) i hz (.inr ⟨rfl,by unfold gap; omega⟩)
      · exact h (i-1) (by omega) n (by omega) i hz (.inr ⟨rfl,by unfold gap; omega⟩)
    · intro i hi hz
      by_cases lo : i < 2
      · exact h (i+2) (by omega) (n+1) (by omega) i hz (.inl ⟨rfl,by unfold gap; omega⟩)
      · exact h (i-2) (by omega) (n+1) (by omega) i hz (.inl ⟨rfl,by unfold gap; omega⟩)
  · rintro ⟨h1,h2⟩ j hj r hr i z atk
    rcases atk with ⟨t,d⟩ | ⟨t,d⟩ <;> unfold gap at d
    · rw [show r=n+1 by omega] at z
      exact h2 i (by omega) z
    · rw [show r=n by omega] at z
      exact h1 i (by omega) z

def Adjacent (a : Nat → Nat) : Prop :=
  ∀ k, ∃ t, Ones (a t) k ∧ Ones (a (t+1)) k

theorem windows_adjacent (g : Greedy a) (w : Windows a) : Adjacent a := by
  intro k
  obtain ⟨T,ht⟩ := lateLarge g (2^k)
  obtain ⟨t,htt,h⟩ := w (k+4) (T+2)
  have f : ∀ j, j < k+4 → Free a (t-2+2) j := by
    rw [show t-2+2=t by omega]
    exact fun j hj => h j ((power_zero_iff j).mpr hj)
  obtain ⟨u,v⟩ := (neighbours (by omega : 4 ≤ k+4)).mp f
  exact ⟨t-2, clear_ones (fun i hi => u i (by omega)) (ht _ (by omega)),
              clear_ones (fun i hi => v i (by omega)) (ht _ (by omega))⟩

theorem adjacent_windows (h : Adjacent a) : Windows a := by
  intro k T
  obtain ⟨B,hB⟩ := finiteBound a T
  obtain ⟨t, u, v⟩ := h (k+B+6)
  have late : T ≤ t := by
    by_cases e : t < T
    · have hsmall := hB t e
      have hh := Nat.lt_two_pow_self (n:=k+B+6)
      unfold Ones at u
      rw [Nat.mod_eq_of_lt (by omega : a t < 2^(k+B+6))] at u
      omega
    · omega
  have f := (neighbours (a:=a) (n:=t) (by omega : 4 ≤ k+4)).mpr
    ⟨fun i hi => ones_clear u i (by omega),fun i hi => ones_clear v i (by omega)⟩
  exact ⟨t+2,by omega,fun j hj => f j (by have := (power_zero_iff j).mp hj; omega)⟩

theorem adjacent_iff (g : Greedy a) : Adjacent a ↔ Full a :=
  ⟨fun h => full_of_windows g (adjacent_windows h),
   fun f => windows_adjacent g (witnesses_windows g (witnesses_of_full f))⟩

theorem clean_preceded (g : Greedy a) (h : ∀ i, ¬ ZeroBit (a n) i)
    (t : Nat) (ht : t < n) : a t < a n := by
    have el : Eligible a t (a n) :=
      ⟨fun r hr e => by have := distinct g e; omega, fun _ _ _ j _ z => (h j z).elim⟩
    exact Nat.lt_of_le_of_ne ((g t).2 _ el) (fun e => by have := distinct g e; omega)

/-- An all-ones row always occurs by its own numerical value. -/
theorem clean_time (g : Greedy a) (h : ∀ i, ¬ ZeroBit (a n) i) : n ≤ a n := by
  have smaller := clean_preceded g h
  have bd := count_le (fun _ => True) (fun _ => True) (fun i j => a i = j) n (a n)
    (fun t ht _ => ⟨a t,smaller t ht,trivial,rfl⟩)
    (fun _ _ _ e e' => distinct g (e.trans e'.symm))
  rwa [all_count, all_count] at bd

theorem clear_large (g : Greedy a) (hk : 0 < K) (h : Clear (a n) K) (hv : a n < 2^K) :
    n ≤ a n ∧ a n = 2^((a n).log2+1)-1 := by
  have hn : a n ≠ 0 := by
    intro e
    exact h 0 hk (by rw [e]; exact ⟨Nat.zero_le _,rfl⟩)
  have hl := (Nat.log2_lt hn).mpr hv
  have clear : ∀ i, ¬ ZeroBit (a n) i := fun i hz =>
    h i (Nat.lt_of_le_of_lt hz.1 hl) hz
  refine ⟨clean_time g clear, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < (a n).log2+1
  · rw [decide_eq_true hi]
    cases he : (a n).testBit i with
    | true => rfl
    | false => exact (clear i ⟨by omega,he⟩).elim
  · rw [decide_eq_false hi]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem clear_dichotomy (g : Greedy a) (h : Clear (a n) (K+1)) :
    2^(K+1)-1 ≤ a n ∨
    (a n < 2^K ∧ n ≤ a n ∧ ∀ t, t < n → a t < a n) := by
  by_cases hv : 2^(K+1)-1 ≤ a n
  · exact .inl hv
  obtain ⟨ht,he⟩ := clear_large g (Nat.succ_pos _) h (by omega)
  have he' : (a n).log2 < K := by
    by_cases hge : K ≤ (a n).log2
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hge)
      omega
    · omega
  have hl : a n < 2^K := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact .inr ⟨hl,ht,clean_preceded g (fun i z => h i (by have := z.1; omega) z)⟩

theorem clear_predecessors (g : Greedy a) (hk : 4 ≤ K) (h : Pattern K (a n)) :
    Clear (a (n-2)) (K+1) ∧ Clear (a (n-1)) (K+2) := by
  have := index_bound g h (by omega)
  have := Nat.lt_two_pow_self (n:=K)
  rw [show n-1 = n-2+1 by omega]
  apply (neighbours hk).mp
  rw [show n-2+2 = n by omega]
  exact free_prefix g h

theorem suffix_of_clear (h : Clear v K) (hv : 2^K-1 ≤ v) : Ones v K := by
  by_cases h' : 2^K ≤ v
  · exact clear_ones h h'
  · unfold Ones
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem shannon_adjacent : Adjacent shannon ↔ Full shannon :=
  adjacent_iff shannon_greedy

end Knight.Shield
#print axioms Knight.Shield.neighbours
#print axioms Knight.Shield.shannon_adjacent
