import SingleZero
open Knight
namespace Proposal

/-- No greedy assumption at the intervening times. -/
def asks (a : Nat → Nat) (t x : Nat) : Prop :=
  Eligible a t x ∧ ∀ y, Eligible a t y → x ≤ y

theorem earlier {a : Nat → Nat} {t x y : Nat} (h : asks a t x) (lt : y < x)
    (ok : ∀ i, ZeroBit y i → Free a t i) :
    ∃ r, r < t ∧ a r = y := by
  by_cases e : ∃ r, r < t ∧ a r = y
  · exact e
  have hn : ∀ r < t, a r ≠ y := fun r hr he => e ⟨r, hr, he⟩
  have hy : Eligible a t y := ⟨hn, fun r hr i j zi zj => ok j zj r hr i zi⟩
  exact False.elim (Nat.not_le_of_lt lt (h.2 y hy))

theorem fresh {a : Nat → Nat} {t u x y : Nat} (_hx : asks a t x)
    (hy : asks a u y) (stored : ∃ r, t ≤ r ∧ r < u ∧ a r = x) : x ≠ y := by
  obtain ⟨r, _, hr, he⟩ := stored
  exact fun eq => hy.1.1 r hr (he.trans eq)

def meets (a : Nat → Nat) (t b n : Nat) : Prop :=
  ∃ g, b ≤ g ∧ g < b+n ∧ Z a t g

def twice (x b n : Nat) : Prop :=
  ∀ g, b ≤ g → g < b+n →
    (∃ i, ZeroBit x i ∧ gap g i = 1) ∧ (∃ j, ZeroBit x j ∧ gap g j = 2)

theorem forbidden {a : Nat → Nat} {t x b n : Nat}
    (h : meets a t b n ∨ meets a (t+1) b n) (bad : twice x b n) :
    ¬ Eligible a (t+2) x := by
  intro le
  rcases h with ⟨g,bg,gn,z⟩|⟨g,bg,gn,z⟩
  · obtain ⟨i,zi,hi⟩ := (bad g bg gn).1
    exact le.2 t (by omega) g i z zi (.inr ⟨rfl,hi⟩)
  · obtain ⟨i,zi,hi⟩ := (bad g bg gn).2
    exact le.2 (t+1) (by omega) g i z zi (.inl ⟨rfl,hi⟩)

theorem buffer {a : Nat → Nat} {t b n x : Nat} (n5 : 5 ≤ n)
    (xx : a t = x) (cov : ∀ g, b ≤ g → g < b+n → ∃ j, ZeroBit x j ∧ gap g j = 2) :
    meets a t b n := by
  obtain ⟨j,z,h⟩ := cov (b+2) (by omega) (by omega)
  unfold gap at h
  subst x
  exact ⟨j, by omega, by omega, z⟩

theorem openSite {a : Nat → Nat} {t b n g : Nat}
    (last : ¬meets a (t+1) b n) (inside : b+2 ≤ g ∧ g+2 < b+n)
    (test : ∀ j, Z a t j → gap j g ≠ 1) : Free a (t+2) g := by
  intro r hr i z h
  rcases h with ⟨e,d⟩|⟨e,d⟩
  · unfold gap at d
    have rr : r = t+1 := by omega
    subst r
    exact last ⟨i,by omega,by omega,z⟩
  · have rr : r=t := by omega
    subst r
    exact test i z d

/-- The deletion part of the insertion count. -/
theorem decode {b n : Nat} {S T : Nat → Prop} (x y : Nat → Prop)
    (sx : ∀ i, S i → b ≤ i ∧ i < b+n)
    (sy : ∀ i, T i → b ≤ i ∧ i < b+n)
    (ox : ∀ i, b ≤ i → i < b+n → ¬x i)
    (oy : ∀ i, b ≤ i → i < b+n → ¬y i)
    (e : ∀ i, (x i ∨ S i) ↔ (y i ∨ T i)) :
    (∀ i, x i ↔ y i) ∧ (∀ i, S i ↔ T i) := by
  have sep : ∀ i, (x i ↔ y i) ∧ (S i ↔ T i) := by
    intro i
    by_cases h : b ≤ i ∧ i < b+n
    · have h1 := ox i h.1 h.2
      have h2 := oy i h.1 h.2
      simpa [h1,h2] using e i
    · have h1 : ¬ S i := fun hi => h (sx i hi)
      have h2 : ¬ T i := fun hi => h (sy i hi)
      simpa [h1,h2] using e i
  exact ⟨fun i => (sep i).1,fun i => (sep i).2⟩

#check earlier
#check fresh
#check forbidden
#check buffer
#check openSite
#check decode
#print axioms earlier
#print axioms fresh
#print axioms forbidden
#print axioms buffer
#print axioms openSite
#print axioms decode
end Proposal

