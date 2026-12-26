import Std
/- The descent in README.md. A pair encodes one component:
  (number of marked columns, number of exceptional rows).
  The graph argument and the exchanges producing the next state
  are separate from this arithmetic proof. -/
namespace CubicDescent

abbrev Part := Nat × Nat
def slots (L : List Part) : Nat := (L.map Prod.fst).sum
def thin (L : List Part) : Nat := (L.map Prod.snd).sum
def legal (p : Part) : Prop := ∃ k : Nat, p.1 + p.2 = 3*k

theorem small_components (L : List Part) (degree : ∀ p ∈ L, legal p)
    (small : ∀ p ∈ L, p.1 < 2) : slots L ≤ thin L := by
  induction L with
  | nil => simp [slots, thin]
  | cons p tail ih =>
    obtain ⟨k, hk⟩ := degree p (by simp)
    have hp := small p (by simp)
    have ht := ih (fun q hq => degree q (by simp [hq]))
                  (fun q hq => small q (by simp [hq]))
    simp only [slots,thin,List.map_cons,List.sum_cons] at ht ⊢
    omega

theorem two_marks {L : List Part} (degree : ∀ p ∈ L, legal p)
    (inv : slots L = 2*thin L+6) : ∃ p ∈ L, 2 ≤ p.1 := by
  apply Classical.byContradiction
  intro no
  have sm : ∀ p ∈ L, p.1 < 2 := by
    intro p hp
    exact Nat.lt_of_not_ge (fun h => no ⟨p,hp,h⟩)
  have := small_components L degree sm
  omega

theorem preserve {s t s' t' u : Nat} (old : s = 2*t+6)
    (newSlots : s'+2 = s+2*u) (newThin : t'+2 = t+1+u) :
    s' = 2*t'+6 := by omega

/-- The exchange hypothesis includes the choice of the decomposition. -/
theorem descent (bad : Nat → Nat → Nat → Prop)
    (step : ∀ n s t, bad n s t → ∃ L : List Part,
      slots L = s ∧ thin L = t ∧ (∀ p ∈ L, legal p) ∧
      (6 ≤ s → (∃ p ∈ L, 2 ≤ p.1) →
        ∃ n' s' t' u : Nat, n = n'+2 ∧ s'+2 = s+2*u ∧ t'+2 = t+1+u ∧ bad n' s' t'))
    (n : Nat) : ¬bad n 8 1 := by
  suffices all : ∀ m s t : Nat, s = 2*t+6 → ¬bad m s t from all n 8 1 rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro s t inv b
    obtain ⟨L,sl,th,de,freeze⟩ := step m s t b
    have pair := two_marks de (by omega)
    obtain ⟨m',s',t',u,dec,ns,nt,b'⟩ := freeze (by omega) pair
    exact ih m' (by omega) s' t' (preserve inv ns nt) b'

#print axioms descent
end CubicDescent
