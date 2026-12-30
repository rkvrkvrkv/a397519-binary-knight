import Transport
open Knight
namespace RealExample
def word (n : Nat) : Nat :=
  [0,1,2,3,6,4,7,15,5,8,13,31,21,10,23,11,29,14,37,30,61,26][n]?.getD 0

def ok (n v : Nat) : Prop :=
  (∀ r : Fin n, word r.val ≠ v) ∧
  ∀ r : Fin n, (n = r.val+1 ∨ n = r.val+2) →
    ∀ i : Fin ((word r.val).log2+1), ∀ j : Fin (v.log2+1), (word r.val).testBit i.val = false →
      v.testBit j.val = false → ¬ ((n=r.val+1 ∧ gap i.val j.val = 2) ∨ (n=r.val+2 ∧ gap i.val j.val = 1))
instance (n v : Nat) : Decidable (ok n v) := by unfold ok; infer_instance

theorem ok_iff (n v : Nat) : ok n v ↔ Eligible word n v := by
  constructor
  · intro h
    refine ⟨fun r hr => h.1 ⟨r,hr⟩,?_⟩
    intro r hr i j hi hj atk
    have e : n = r+1 ∨ n=r+2 := by rcases atk with a|a; exact .inl a.1; exact .inr a.1
    exact h.2 ⟨r,hr⟩ e ⟨i,Nat.lt_succ_of_le hi.1⟩ ⟨j,Nat.lt_succ_of_le hj.1⟩ hi.2 hj.2 atk
  · intro h
    refine ⟨fun r => h.1 r.val r.isLt,?_⟩
    intro r _ i j bi bj
    exact h.2 r.val r.isLt i.val j.val ⟨Nat.le_of_lt_succ i.isLt,bi⟩ ⟨Nat.le_of_lt_succ j.isLt,bj⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cert : ∀ n < 22, ok n (word n) ∧ ∀ v < word n, ¬ok n v := by
  decide +kernel

theorem sound (n : Nat) (hn : n < 22) : shannon n = word n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have prev : ∀ r < n, shannon r = word r := fun r hr => ih r hr (by omega)
    have c := cert n hn
    have a := (shannon_greedy n).2 _ (sameHistory (fun r hr => (prev r hr).symm)
      ((ok_iff n _).mp c.1))
    have b : ¬ shannon n < word n := fun h =>
      c.2 _ h ((ok_iff n _).mpr (sameHistory prev (shannon_greedy n).1))
    omega

theorem example21 : shannon 21 = 26 ∧ Free shannon 21 0 ∧ Free shannon 21 2 := by
  have hw : shannon 21 = 26 := (sound 21 (by decide)).trans (by decide)
  refine ⟨hw,legal shannon_greedy ?_,legal shannon_greedy ?_⟩ <;>
    unfold Z <;> rw [hw] <;> unfold ZeroBit <;> decide

theorem exampleApplied : ∃ u < 21, shannon u = 10 ∧ Free shannon (u+1) 1 ∧ Free shannon (u+2) 0 :=
  R3.nonemptyExample 21 (by rw [example21.1]; decide) example21.2.1 example21.2.2
end RealExample
#print axioms RealExample.exampleApplied

