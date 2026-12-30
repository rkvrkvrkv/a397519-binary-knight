import Cross
open Knight
namespace Records
def Open (a : Nat → Nat) (k B t : Nat) : Prop :=
  2^k ≤ a t ∧ ∃ holes : List Nat, holes.length ≤ B ∧
  ∀ i < k, i ∉ holes → Free a t i
def Thin (v k B : Nat) : Prop :=
  2^k ≤ v ∧ v < 2^(k+1) ∧ ∃ holes : List Nat, holes.length ≤ B ∧
  ∀ i < k, i ∉ holes → ZeroBit v i
def First (P : Nat → Prop) (t : Nat) := P t ∧ ∀ u < t, ¬ P u
variable {a : Nat → Nat} {t k B : Nat}
theorem smallBit {x i : Nat} (h : x<2^(k+1)) (hk : k≥1) (z : ZeroBit x i) : i<k := by
  by_cases e : x=0
  · subst x
    have := z.1
    have c0 : Nat.log2 0 = 0 := by decide
    omega
  have up := (Nat.log2_lt e).mpr h
  have lo : i ≠ x.log2 := by
    intro same
    have hz := z.2
    rw [same,Nat.testBit_log2 e] at hz
    contradiction
  have := z.1
  omega
theorem realize (g : Greedy a) (h : Open a k B t) :
    ∃ u ≤ t, Thin (a u) k B ∧ (∀ i < k, Free a t i ↔ Z a u i) := by
  obtain ⟨le,E,hE,good⟩ := h
  obtain ⟨v,hv⟩ := Cross.bits (k+1) (fun i => ¬(i<k ∧ Free a t i))
  have b : 2^k ≤ v := by
    apply Nat.le_of_testBit
    intro i hi
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at hi
    exact (hv i).mpr ⟨by omega,fun h => by omega⟩
  have pos := Nat.two_pow_pos k
  have up := (hv v.log2).mp (Nat.testBit_log2 (by omega))
  have lo := (Nat.le_log2 (by omega : v ≠ 0)).mpr b
  have cap := (Nat.log2_lt (by omega : v ≠ 0)).mp up.1
  have zeros : ∀ i, ZeroBit v i ↔ i<k ∧ Free a t i := by
    intro i
    constructor
    · intro z
      apply Classical.byContradiction
      intro no
      have := (hv i).mpr ⟨Nat.lt_of_le_of_lt z.1 up.1,no⟩
      exact Bool.noConfusion (z.2.symm.trans this)
    · intro f
      refine ⟨by omega,?_⟩
      cases eq : v.testBit i with
      | false => rfl
      | true => exact False.elim (((hv i).mp eq).2 f)
  have cut : v ≤ a t := by
    by_cases large : 2^(k+1) ≤ a t
    · omega
    have q := (Nat.le_log2 (by omega : a t ≠ 0)).mpr le
    apply Nat.le_of_testBit
    intro i hi
    obtain ⟨low,no⟩ := (hv i).mp hi
    cases z : (a t).testBit i with
    | true => rfl
    | false =>
      have zz : Z a t i := ⟨by omega,z⟩
      have e : i<k := by
        by_cases eq : i=k
        · have u := (Nat.log2_lt (by omega : a t ≠ 0)).mpr (by omega : a t < 2^(k+1))
          have c := Nat.testBit_log2 (by omega : a t ≠ 0)
          rw [show (a t).log2=i by omega,z] at c
          contradiction
        omega
      exact False.elim (no ⟨e,legal g zz⟩)
  have old : ∃ u ≤ t, a u=v := by
    by_cases e : v=a t
    · exact ⟨t,by omega,e.symm⟩
    obtain ⟨u,hu,eq⟩ := earlier g (n:=t) (v:=v) (by omega)
      (fun i z => ((zeros i).mp z).2)
    exact ⟨u,by omega,eq⟩
  obtain ⟨u,hu,eq⟩ := old
  refine ⟨u,hu,?_,?_⟩
  · rw [eq]
    exact ⟨b,cap,E,hE,fun i hi ne => (zeros i).mpr ⟨hi,good i hi ne⟩⟩
  · intro i hi
    unfold Z
    rw [eq,zeros]
    exact ⟨fun f => ⟨hi,f⟩,fun h => h.2⟩
theorem back (g : Greedy a) (h : Thin (a t) k B) : Open a k B t := by
  obtain ⟨lo,_,E,hE,f⟩ := h
  exact ⟨lo,E,hE,fun i hi ne => legal g (f i hi ne)⟩
theorem first (g : Greedy a) (h : First (Open a k B) t) :
    Thin (a t) k B ∧ ∀ i < k, Free a t i ↔ Z a t i := by
  obtain ⟨u,hu,thin,full⟩ := realize g h.1
  have same : u=t := by
    by_cases e : u=t
    · exact e
    · exact False.elim (h.2 u (by omega) (back g thin))
  subst u
  exact ⟨thin,full⟩
theorem hit (g : Greedy a) (k t B : Nat) :
    First (Open a k B) t ↔ First (fun u => Thin (a u) k B) t := by
  constructor
  · intro h
    exact ⟨(first g h).1,fun u hu z => h.2 u hu (back g z)⟩
  · intro h
    refine ⟨back g h.1,?_⟩
    intro u hu z
    obtain ⟨v,hv,thin,_⟩ := realize g z
    exact h.2 v (by omega) thin
theorem later {s : Nat} (g : Greedy a) (lt : t<s) (sm : a s<a t) :
    ∃ i, Z a s i ∧ ¬Free a t i := by
  apply Classical.byContradiction
  intro no
  obtain ⟨v,hv,ev⟩ := earlier g sm (fun i z => Classical.byContradiction
    (fun nf => no ⟨i,z,nf⟩))
  have e := distinct g ev
  omega
theorem doubleRise (g : Greedy a) (hk : 1≤k) (h : First (Open a k B) t)
    (nbr : ∀ i < k, ¬Free a t i → ∀ d, d=1 ∨ d=2 →
      ∃ j < k, Free a t j ∧ gap j i=d) :
    a t < a (t+1) ∧ a t < a (t+2) := by
  obtain ⟨thin,full⟩ := first g h
  have goal : ∀ s, s=t+1 ∨ s=t+2 → a t<a s := by
    intro s step
    by_cases eq : a s=a t
    · have := distinct g eq; omega
    by_cases small : a s<a t
    · obtain ⟨i,z,nf⟩ := later g (t:=t) (s:=s) (by omega) small
      have hi := smallBit (Nat.lt_trans small thin.2.1) hk z
      rcases step with rfl|rfl
      · obtain ⟨j,hj,f,d⟩ := nbr i hi nf 2 (.inr rfl)
        exact False.elim (oneApart g ((full j hj).mp f) z (by unfold gap at d; omega))
      · obtain ⟨j,hj,f,d⟩ := nbr i hi nf 1 (.inl rfl)
        exact False.elim (twoApart g ((full j hj).mp f) z (by unfold gap at d; omega))
    · omega
  exact ⟨goal _ (.inl rfl),goal _ (.inr rfl)⟩
end Records
#print axioms Records.hit
#print axioms Records.doubleRise
