import SingleZero
open Knight
namespace R3
variable {a : Nat → Nat} {n i x v : Nat}
theorem stay (g : Greedy a) (z : Z a n i)
    (iso : ∀ j, gap j i = 1 → ¬Z a n j) : Free a (n+2) i := by
  intro r hr j zj h
  rcases h with ⟨eq,d⟩|⟨eq,d⟩
  · have e : r = n+1 := by omega
    subst r
    exact oneApart g z zj (by unfold gap at d; omega)
  · have e : r = n := by omega
    subst r
    exact iso j d zj

theorem pass (g : Greedy a) (z : Z a n x) (w : Z a n (x+2))
    (near : gap i x = 1 ∨ gap i (x+2) = 1)
    (clean : ∀ j, gap j i = 2 → ¬ Z a n j) : Free a (n+1) i := by
  intro r hr j zj h
  rcases h with ⟨eq,d⟩|⟨eq,d⟩
  · have e : r = n := by omega
    subst r
    exact clean j d zj
  · have e : n = r+1 := by omega
    have aux : gap j x = 2 ∨ gap j (x+2) = 2 := by
      unfold gap at *
      omega
    rcases aux with h1|h2
    · exact legal g z r (by omega) j zj (.inl ⟨e,h1⟩)
    · exact legal g w r (by omega) j zj (.inl ⟨e,h2⟩)

/-- One common earlier time works for every transmitted child. -/
theorem simultaneous (g : Greedy a) (lt : v < a n)
    (ok : ∀ i, ZeroBit v i → Free a n i) :
    ∃ u < n, a u = v ∧
      (∀ x i, ZeroBit v x → ZeroBit v (x+2) →
        (gap i x = 1 ∨ gap i (x+2) = 1) →
        (∀ j, gap j i = 2 → ¬ ZeroBit v j) → Free a (u+1) i) ∧
      (∀ i, ZeroBit v i → (∀ j, gap j i = 1 → ¬ ZeroBit v j) →
        Free a (u+2) i) := by
  obtain ⟨u,hu,ev⟩ := earlier g lt ok
  subst v
  exact ⟨u,hu,rfl,fun _ _ z w near clean => pass g z w near clean,
    fun _ z iso => stay g z iso⟩

theorem concrete : Greedy shannon ∧ (∃ n, shannon n = 0) := by
  have g := shannon_greedy
  refine ⟨g,0,?_⟩
  have h : Eligible shannon 0 0 := by
    constructor
    · intro r hr; omega
    · intro r hr; omega
  have := (g 0).2 0 h
  omega

def Late (a : Nat → Nat) (k B : Nat) : Prop :=
  ∀ T, ∃ t, T ≤ t ∧ ∃ holes : List Nat, holes.length ≤ B ∧
    ∀ i, i < k → i ∉ holes → Free a t i

theorem quantifiers (a : Nat → Nat) (B : Nat) :
    (∀ K, ∃ k, K ≤ k ∧ Late a k B) ↔ ∀ k, Late a k B := by
  constructor
  · intro h K T
    obtain ⟨k,le,hk⟩ := h K
    obtain ⟨t,ht,l,hl,ok⟩ := hk T
    exact ⟨t,ht,l,hl,fun i hi => ok i (by omega)⟩
  · exact fun h k => ⟨k, Nat.le_refl k, h k⟩

theorem all_if_zero (h : ∀ K, ∃ k, K ≤ k ∧ Late shannon k 0) :
    ∀ v, ∃ n, shannon n = v := by
  intro v
  apply occursWhenFree shannon_greedy
  intro T
  obtain ⟨t,ht,l,hl,ok⟩ := (quantifiers shannon 0).mp h (v.log2+1) T
  have e : l = [] := List.length_eq_zero_iff.mp (by omega)
  subst l
  exact ⟨t,ht,fun j zj => ok j (Nat.lt_succ_of_le zj.1) (by simp)⟩

theorem nonemptyExample (n : Nat) (h : 15 < shannon n)
    (p : Free shannon n 0) (q : Free shannon n 2) :
    ∃ u < n, shannon u = 10 ∧ Free shannon (u+1) 1 ∧ Free shannon (u+2) 0 := by
  have z10 : ∀ j, ZeroBit 10 j ↔ (j=0 ∨ j=2) := by
    intro j
    by_cases hj : j ≤ 3
    · have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases e with e|e|e|e <;> subst j <;> unfold ZeroBit <;> decide
    · have he : Nat.log2 10 = 3 := by decide
      unfold ZeroBit
      omega
  have ok : ∀ j, ZeroBit 10 j → Free shannon n j := by
    intro j hj
    rcases (z10 j).mp hj with rfl|rfl <;> assumption
  obtain ⟨u,hu,e,a1,a2⟩ := simultaneous shannon_greedy (by omega : 10 < shannon n) ok
  refine ⟨u,hu,e,a1 0 1 ((z10 0).mpr (by decide)) ((z10 2).mpr (by decide))
    (by unfold gap; decide) ?_, a2 0 ((z10 0).mpr (by decide)) ?_⟩ <;>
    intro j d z <;> have := (z10 j).mp z <;> unfold gap at d <;> omega
end R3
#print axioms R3.simultaneous
#print axioms R3.quantifiers
#print axioms R3.all_if_zero
#print axioms R3.concrete
#print axioms R3.nonemptyExample

