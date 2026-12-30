import Transport
open Knight
namespace Cross
abbrev Mask := Nat → Prop
def Recurs (a : Nat → Nat) (k : Nat) (D : Mask) : Prop :=
  ∀ T, ∃ t, T ≤ t ∧ ∀ i < k, D i → Free a t i
def Image (D : Mask) (x : Nat) : Prop :=
  ∀ d, d=1 ∨ d=2 → ∀ y, gap x y = d → ∃ z, D z ∧ gap z y = 3-d
theorem bits (n : Nat) (D : Mask) : ∃ v : Nat, ∀ i, v.testBit i = true ↔ i<n ∧ D i := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    by_cases p : D n
    · refine ⟨v ||| 2^n, ?_⟩
      intro i
      rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,hv,decide_eq_true_eq]
      by_cases e : n=i
      · subst i; simp [p]
      constructor
      · rintro (⟨a,b⟩|rfl)
        · exact ⟨by omega,b⟩
        · contradiction
      · exact fun h => .inl ⟨by omega,h.2⟩
    · refine ⟨v,?_⟩
      intro i
      rw [hv]
      by_cases he : i=n
      · subst i; simp [p]
      exact ⟨fun h => ⟨by omega,h.2⟩,fun h => ⟨by omega,h.2⟩⟩

theorem encode (D : Mask) (k n : Nat) (hk : k≤n) :
    ∃ v : Nat, 2^n ≤ v ∧ ∀ i, ZeroBit v i ↔ i<k ∧ D i := by
  obtain ⟨v,hv⟩ := bits (n+1) (fun i => ¬(i<k ∧ D i))
  have b : 2^n ≤ v := by
    apply Nat.le_of_testBit
    intro i hi
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at hi
    exact (hv i).mpr ⟨by omega,fun h => by omega⟩
  have pos := Nat.two_pow_pos n
  have up := (hv v.log2).mp (Nat.testBit_log2 (by omega))
  have lo := (Nat.le_log2 (by omega : v ≠ 0)).mpr b
  refine ⟨v,b,?_⟩
  intro i
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have := (hv i).mpr ⟨Nat.lt_of_le_of_lt h.1 up.1,no⟩
    exact Bool.noConfusion (h.2.symm.trans this)
  · intro h
    refine ⟨by omega, ?_⟩
    cases t : v.testBit i with
    | false => rfl
    | true => exact False.elim (((hv i).mp t).2 h)
theorem realize {a : Nat → Nat} (g : Greedy a) {D : Mask} {k : Nat}
    (h : Recurs a k D) (T : Nat) :
    ∃ t, T ≤ t ∧ ∀ i, Z a t i ↔ i<k ∧ D i := by
  obtain ⟨b,hb⟩ := finiteBound a T
  obtain ⟨v,hv,exactv⟩ := encode D k (b+k) (by omega)
  have := Nat.lt_two_pow_self (n:=b+k)
  obtain ⟨t,ht⟩ := occursWhenFree g v (by
    intro R
    obtain ⟨n,hn,free⟩ := h R
    exact ⟨n,hn,fun i hi => free i ((exactv i).mp hi).1 ((exactv i).mp hi).2⟩)
  have late : T ≤ t := by
    by_cases e : t<T
    · have := hb t e; omega
    · omega
  exact ⟨t,late,by unfold Z; rw [ht]; exact exactv⟩
theorem transfer {a : Nat → Nat} (g : Greedy a) {D : Mask} {k : Nat}
    (h : Recurs a (k+3) D) : Recurs a k (Image D) := by
  intro T
  obtain ⟨t,ht,m⟩ := realize g h T
  refine ⟨t+3,by omega,?_⟩
  intro x hx cov u hu y hy atk
  rcases atk with ⟨e,d⟩|⟨e,d⟩
  · obtain ⟨z,hz,r⟩ := cov 2 (.inr rfl) y (by unfold gap at *; omega)
    have zz := (m z).mpr ⟨by unfold gap at *; omega,hz⟩
    have eu : u=t+2 := by omega
    subst u
    exact twoApart g zz hy (by unfold gap at *; omega)
  · obtain ⟨z,hz,r⟩ := cov 1 (.inl rfl) y (by unfold gap at *; omega)
    have zz := (m z).mpr ⟨by unfold gap at *; omega,hz⟩
    have eu : u=t+1 := by omega
    subst u
    exact oneApart g zz hy (by unfold gap at *; omega)
theorem realizedOne (T : Nat) :
    ∃ t, T ≤ t ∧ ∀ i, Z shannon t i ↔ i<4 ∧ i=1 := by
  apply realize shannon_greedy (D:=fun j => j=1) (k:=4) _ T
  intro n
  apply Classical.byContradiction
  intro no
  apply column_one_live shannon_greedy
  exact ⟨n,fun t ht ok => no ⟨t,ht,fun i _ e => e.symm ▸ ok⟩⟩
theorem edge : Image (fun z => z=3) 0 ∧ ¬Image (fun _ => False) 0 := by
  constructor
  · intro d hd y h
    exact ⟨3,rfl,by unfold gap at *; omega⟩
  · intro h
    obtain ⟨_,bad,_⟩ := h 1 (.inl rfl) 1 (by decide)
    exact bad
end Cross
#print axioms Cross.realizedOne
#print axioms Cross.encode
#print axioms Cross.realize
#print axioms Cross.transfer

