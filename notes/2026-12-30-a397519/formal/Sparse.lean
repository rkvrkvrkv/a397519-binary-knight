import Transport
import Gap
open Knight Band
namespace Sparse

/-- Two marks on the same parity track leave a physical gap of 2*h.n. -/
def between (h : Hole) (x : Nat) : Prop := h.left < x ∧ x < h.left + 2*h.n
def separated (G : List Hole) : Prop :=
  ∀ x h k, h ∈ G → k ∈ G → between h x → between k x → h=k

theorem equality {g a : Nat} (h : Hole) (hg : 5 ≤ g) (ht : h.n ≤ g) :
    step h a ≤ g ∧ (step h a = g → h.n = g ∧ touches h a ∧ between h a) := by
  by_cases z : touches h a
  · have z' := z
    unfold touches at z'
    simp [step,z,between]
    split <;> try omega
    split <;> omega
  · simp [step,z]
    split <;> omega

theorem only_one {g a : Nat} (G : List Hole) (hg : 5 ≤ g)
    (sep : separated G) (boundG : ∀ h ∈ G, h.n ≤ g) :
    ∀ h ∈ G, ∀ k ∈ G, step h a = g → step k a = g → h=k := by
  intro h hm k km hh hk
  exact sep a h k hm km ((equality h hg (boundG h hm)).2 hh).2.2
    ((equality k hg (boundG k km)).2 hk).2.2

theorem avoid {x y z g : Nat} (h : Hole) (hg : 5 ≤ g) (hmax : h.n ≤ g)
    (d1 : x≠y) (d2 : x≠z) (d3 : y≠z) :
    ∃ a, (a=x ∨ a=y ∨ a=z) ∧ step h a < g := by
  by_cases p : step h x < g
  · exact ⟨x,Or.inl rfl,p⟩
  by_cases q : step h y < g
  · exact ⟨y,Or.inr (Or.inl rfl),q⟩
  refine ⟨z,Or.inr (Or.inr rfl),?_⟩
  have aux : ∀ t, ¬ step h t < g → touches h t := by
    intro t ht
    have := @equality g t h hg hmax
    exact (this.2 (by omega)).2.1
  apply Classical.byContradiction
  intro u
  have one := aux x p
  have two := aux y q
  have three := aux z u
  unfold touches at *
  omega

/-- Simultaneous avoidance, after observing the new list, not the old one. -/
theorem pick {x y z g : Nat} (G : List Hole) (hg : 5 ≤ g)
    (boundG : ∀ h ∈ G, h.n ≤ g)
    (single : ∀ h ∈ G, ∀ k ∈ G, h.n = g → k.n = g → h=k)
    (d1 : x≠y) (d2 : x≠z) (d3 : y≠z) :
    ∃ a, (a=x ∨ a=y ∨ a=z) ∧ ∀ h ∈ G, step h a < g := by
  by_cases some : ∃ h ∈ G, h.n=g
  · obtain ⟨h,hh,he⟩ := some
    obtain ⟨a,hs,hle⟩ := avoid h hg (boundG h hh) d1 d2 d3
    refine ⟨a,hs,?_⟩
    intro k hk
    have e := @equality g a k hg (boundG k hk)
    by_cases v : step k a = g
    · have eq := single h hh k hk he (e.2 v).1
      rwa [← eq]
    · omega
  · refine ⟨x,Or.inl rfl,?_⟩
    intro h hh
    have e := @equality g x h hg (boundG h hh)
    have ne : h.n ≠ g := fun eq => some ⟨h,hh,eq⟩
    omega

/-- The extension at an internal edge on the second output. -/
theorem away_two {a : Nat → Nat} {u x j : Nat}
    (inside : x+2 < j)
    (clean : ∀ i, gap i x = 1 → ¬Z a u i)
    (empty : ∀ i, i<j → i%2=x%2 → ¬Z a (u+1) i) :
    Free a (u+2) x := by
  intro r hr i zi h
  rcases h with ⟨e,d⟩|⟨e,d⟩
  · have eq : r=u+1 := by omega
    subst r
    unfold gap at d
    exact empty i (by omega) (by omega) zi
  · have eq : r=u := by omega
    subst r
    exact clean i d zi

/-- Three steps suffice for a fixed threshold. A large candidate list leaves
    the next choice protected. A small nonempty list triggers a large one.
    E = no gap equal to the threshold after the transition. -/
inductive Mode where | none | few | many deriving DecidableEq
def permitted (a b : Mode) : Prop := a = .few → b = .many
def forces (a b : Mode) : Prop := a = .many ∨ b = .none
theorem triple (a b c : Mode) (good : permitted a b) :
    a = .none ∨ forces a b ∨ forces b c := by
  cases a <;> simp [permitted,forces] at * <;> simp_all

/-- If every represented cell retains its two extremes, no new long gap
    between retained positions is possible. Cells have width w. -/
def thinned (P S : Nat → Prop) (w : Nat) : Prop :=
  ∀ x, P x → ∃ l r, S l ∧ S r ∧ l ≤ x ∧ x ≤ r ∧ l/w=x/w ∧ r/w=x/w
theorem original {P S : Nat → Prop} {w a b : Nat}
    (hw : 0<w) (h : thinned P S w) (span : a+2*w ≤ b)
    (gapS : ∀ y, a<y → y<b → ¬ S y) :
    ∀ x, a<x → x<b → ¬ P x := by
  intro x left right px
  obtain ⟨l,r,sl,sr,lx,xr,el,er⟩ := h x px
  have la : l≤a := by
    apply Classical.byContradiction
    intro e
    exact gapS l (by omega) (by omega) sl
  have br : b≤r := by
    apply Classical.byContradiction
    intro e
    exact gapS r (by omega) (by omega) sr
  have lm := Nat.mod_add_div l w
  have rm := Nat.mod_add_div r w
  rw [el] at lm
  rw [er] at rm
  have lt := Nat.mod_lt l hw
  have rt := Nat.mod_lt r hw
  omega

/-- Arithmetic core of (41), without division or a calculus bound. -/
theorem power (g k : Nat) (hg : 2 ≤ g) :
    (g+k)*(g-2)^k ≤ g*g^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have small : (g-2)^(k+1) ≤ g*g^k := by
      have := Nat.pow_le_pow_left (show g-2 ≤ g by omega) (k+1)
      rwa [Nat.pow_succ g k,Nat.mul_comm (g^k)] at this
    have aux := Nat.mul_le_mul_right (g-2) ih
    rw [Nat.mul_assoc,← Nat.pow_succ] at aux
    rw [show g+(k+1)=g+k+1 by omega,Nat.add_mul,Nat.one_mul,
        Nat.pow_succ g k,← Nat.mul_assoc g]
    have big : g*g^k*g=g*g^k*(g-2)+2*(g*g^k) := by
      rw [Nat.mul_comm 2, ← Nat.mul_add,show g-2+2=g by omega]
    rw [big]
    exact Nat.add_le_add aux (by omega)

theorem telescope {u v g k : Nat} (hg : 2 ≤ g) (e : g*v ≤ (g+k)*u) :
    v*(g-2)^k ≤ u*g^k := by
  apply Nat.le_of_mul_le_mul_left (c:=g) _ (by omega)
  rw [← Nat.mul_assoc, Nat.mul_left_comm g u]
  apply Nat.le_trans (Nat.mul_le_mul_right _ e)
  rw [Nat.mul_comm (g+k) u,Nat.mul_assoc]
  exact Nat.mul_le_mul_left u (power g k hg)

theorem polynomial (d g : Nat → Nat) (k n : Nat)
    (shrink : ∀ i, i<n → g i = g (i+1)+2)
    (increase : ∀ i, i<n → g i*d (i+1) ≤ (g i+k)*d i) :
    d n*(g n)^k ≤ d 0*(g 0)^k := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have e := shrink n (by omega)
    have b := telescope (by omega : 2 ≤ g n) (increase n (by omega))
    rw [show g n-2=g (n+1) by omega] at b
    exact Nat.le_trans b (ih (fun i hi => shrink i (by omega))
      (fun i hi => increase i (by omega)))

example : 8*(101-2)^4 ≤ 8*101^4 := by decide
example : permitted .few .many ∧ ¬ permitted .few .none := by simp [permitted]
example : thinned (fun i => i%2=0) (fun i => i%2=0) 4 := by
  intro x hx
  exact ⟨x,x,hx,hx,Nat.le_refl _,Nat.le_refl _,rfl,rfl⟩
end Sparse
#print axioms Sparse.only_one
#print axioms Sparse.pick
#print axioms Sparse.away_two
#print axioms Sparse.triple
#print axioms Sparse.original
#print axioms Sparse.polynomial
