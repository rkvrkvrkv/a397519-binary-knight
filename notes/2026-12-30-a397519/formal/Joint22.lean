import Closure21
open Knight Cross Closure21
namespace Joint22
variable {a : Nat → Nat} {n i h k : Nat} {D : Mask}

/-- At one of arbitrarily late exact rows, freeze both following finite free sets.
    Every submask of the first can then be realized exactly before applying the
    first-output operator. The second enjoys recurrence in the same selection. -/
theorem freeze {α : Type} (L : List α) (p : α → Nat → Prop)
    (many : ∀ T, ∃ t, T ≤ t ∧ ∃ x ∈ L, p x t) :
    ∃ x ∈ L, ∀ T, ∃ t, T ≤ t ∧ p x t := by
  induction L with
  | nil =>
    obtain ⟨_,_,_,q,_⟩ := many 0
    cases q
  | cons x L ih =>
    by_cases ok : ∀ T, ∃ t, T ≤ t ∧ p x t
    · exact ⟨x,by simp,ok⟩
    have endx : ∃ T, ∀ t, T ≤ t → ¬p x t := by
      apply Classical.byContradiction
      intro nh
      apply ok
      intro T
      apply Classical.byContradiction
      intro no
      exact nh ⟨T,fun t ht hz => no ⟨t,ht,hz⟩⟩
    obtain ⟨T,hT⟩ := endx
    have later : ∀ u, ∃ t, u ≤ t ∧ ∃ y ∈ L, p y t := by
      intro u
      obtain ⟨t,ht,y,m,r⟩ := many (u+T)
      rcases List.mem_cons.mp m with rfl|e
      · exact False.elim (hT t (by omega) r)
      · exact ⟨t,by omega,y,e,r⟩
    obtain ⟨y,m,r⟩ := ih later
    exact ⟨y,List.mem_cons_of_mem _ m,r⟩

abbrev PairMask := Mask × Mask
theorem paired (g : Greedy a) (R : Recurs a k D)
    (bound : ∀ i, D i → i<k)
    (L : List PairMask)
    (loc : ∀ t, Z a t = D → ∃ q ∈ L,
       (∀ i, q.1 i → Free a (t+1) i) ∧ (∀ i, q.2 i → Free a (t+2) i))
    (inside : ∀ q ∈ L, ∀ i, q.1 i → i<k) :
    ∃ q ∈ L, Recurs a k q.2 ∧ Recurs a k (out 1 q.1) := by
  let p := fun (q : PairMask) (t : Nat) =>
    (∀ i, q.1 i → Free a (t+1) i) ∧ (∀ i, q.2 i → Free a (t+2) i)
  have hits : ∀ T, ∃ t, T ≤ t ∧ ∃ q ∈ L, p q t := by
    intro T
    obtain ⟨t,ht,z⟩ := realize g R T
    have eq : Z a t = D := by
      funext j
      apply propext
      exact (z j).trans ⟨fun u => u.2,fun hj => ⟨bound j hj,hj⟩⟩
    exact ⟨t,ht,loc t eq⟩
  obtain ⟨q,m,r⟩ := freeze L p hits
  have rq : Recurs a k q.1 := by
    intro T
    obtain ⟨t,ht,b,u⟩ := r T
    exact ⟨t+1,by omega,fun i _ => b i⟩
  refine ⟨q,m,?_,liftOutput g rq (inside q m) (fun _ x => x)⟩
  intro T
  obtain ⟨t,ht,b,u⟩ := r T
  exact ⟨t+2,by omega,fun i _ => u i⟩

def patch (h i : Nat) : Prop :=
  i=h+1 ∨ i=h+3 ∨ i=h+6 ∨ i=h+8 ∨ i=h+13 ∨ i=h+18 ∨ i=h+20 ∨ i=h+25 ∨ i=h+27
def rails (h i : Nat) : Prop :=
  i=h ∨ i=h+2 ∨ i=h+7 ∨ i=h+9 ∨ i=h+17 ∨ i=h+19 ∨ i=h+24 ∨ i=h+26

theorem direct (g : Greedy a)
    (eq : ∀ j, h≤j → j≤h+28 → (Z a n j ↔ patch h j)) :
    Free a (n+2) (h+10) ∨ Free a (n+2) (h+16) ∨
      Z a (n+1) (h+12) ∧ Z a (n+1) (h+14) := by
  by_cases f : Free a (n+2) (h+10)
  · exact .inl f
  by_cases b : Free a (n+2) (h+16)
  · exact .inr (.inl b)
  refine .inr (.inr ⟨?_,?_⟩)
  · obtain e|e|⟨j,l,z⟩|r := blocked (d:=h+9) f
    · have := (eq _ (by omega) (by omega)).mp e; unfold patch at this; omega
    · have := (eq _ (by omega) (by omega)).mp e; unfold patch at this; omega
    · have u := (eq (h+6) (by omega) (by omega)).mpr (by unfold patch; omega)
      exact False.elim (oneApart g u z (by omega))
    · exact r
  · obtain e|e|⟨j,l,z⟩|r := blocked (d:=h+15) b
    · have := (eq _ (by omega) (by omega)).mp e; unfold patch at this; omega
    · have := (eq _ (by omega) (by omega)).mp e; unfold patch at this; omega
    · have j14 : j=h+14 := by omega
      exact j14 ▸ z
    · have u := (eq (h+20) (by omega) (by omega)).mpr (by unfold patch; omega)
      exact False.elim (oneApart g u r (by omega))

theorem bridge (g : Greedy a) (lo : ∀ j, rails h j → Z a n j)
    (hi : ∀ j, h≤j → j≤h+26 → Z a n j → rails h j ∨ j=h+12 ∨ j=h+14)
    (u : Z a n (h+12)) (v : Z a n (h+14)) :
    Free a (n+1) (h+13) ∧ Free a (n+1) (h+23) := by
  have a24 := lo (h+24) (by unfold rails; omega)
  have a26 := lo (h+26) (by unfold rails; omega)
  constructor
  · apply R3.pass g u v (by unfold gap; omega)
    intro j e z
    unfold gap at e
    have := hi j (by omega) (by omega) z
    unfold rails at this
    omega
  · apply R3.pass g a24 a26 (by unfold gap; omega)
    intro j e z
    unfold gap at e
    have := hi j (by omega) (by omega) z
    unfold rails at this
    omega

theorem feasible :
    (∀ i ∈ [1,3,6,8,13,18,20,25,27], ∀ j ∈ [1,3,6,8,13,18,20,25,27],
       (i:Nat)-j+(j-i) ≠ 1) ∧
    (∀ i ∈ [1,3,6,8,13,18,20,25,27], ∀ j ∈ [0,2,7,9,12,14,17,19,24,26],
       (i:Nat)-j+(j-i) ≠ 2) := by decide
def seed (i : Nat) := i=1 ∨ i=6 ∨ i=8
def lowA (i : Nat) := i=1 ∨ i=4 ∨ i=6 ∨ i=8
def lowB (i : Nat) := i=2 ∨ i=5 ∨ i=7 ∨ i=9

theorem small (g : Greedy a) (eq : Z a n = seed) :
    (∀ i, lowA i → Free a (n+2) i) ∨ (∀ i, lowB i → Free a (n+1) i) := by
  have x6 : Z a n 6 := by rw [eq];unfold seed;omega
  have x8 : Z a n 8 := by rw [eq];unfold seed;omega
  by_cases y : Z a (n+1) 2
  · right
    intro i hi
    by_cases ii : i=2
    · subst i;exact legal g y
    apply R3.pass g x6 x8 (by unfold lowB gap at *;omega)
    rw [eq]
    unfold gap seed lowB at *
    omega
  · left
    intro i hi
    by_cases ii : i=4
    · subst i
      apply Classical.byContradiction
      intro f
      obtain e|e|⟨j,l,z⟩|r := blocked (d:=3) f
      · rw [eq] at e;unfold seed at e;omega
      · rw [eq] at e;unfold seed at e;omega
      · exact y ((show j=2 by omega) ▸ z)
      · exact oneApart g x8 r (by omega)
    apply R3.stay g
    · rw [eq];unfold seed lowA at *;omega
    · rw [eq];unfold gap seed lowA at *;omega

theorem exceptional (r : Recurs shannon 9 seed) :
    Recurs shannon 9 lowA ∨ Recurs shannon 10 lowB := by
  let p := fun (q : Bool) (t : Nat) =>
    if q then (∀ i, lowA i → Free shannon (t+2) i)
    else (∀ i, lowB i → Free shannon (t+1) i)
  have ex : ∀ T, ∃ t, T ≤ t ∧ ∃ q ∈ [true,false], p q t := by
    intro T
    obtain ⟨t,ht,m⟩ := realize shannon_greedy r T
    have e : Z shannon t = seed := by
      funext j
      apply propext
      rw [m]
      unfold seed
      omega
    rcases small shannon_greedy e with h|h
    · exact ⟨t,ht,true,by simp,h⟩
    · exact ⟨t,ht,false,by simp,h⟩
  obtain ⟨q,_,h⟩ := freeze _ p ex
  cases q with
  | false =>
    right
    intro T
    obtain ⟨t,ht,x⟩ := h T
    exact ⟨t+1,by omega,fun i _ => x i⟩
  | true =>
    left
    intro T
    obtain ⟨t,ht,x⟩ := h T
    exact ⟨t+2,by omega,fun i _ => x i⟩

end Joint22
#print axioms Joint22.freeze
#print axioms Joint22.paired
#print axioms Joint22.direct
#print axioms Joint22.bridge
#print axioms Joint22.feasible


#print axioms Joint22.small
#print axioms Joint22.exceptional
