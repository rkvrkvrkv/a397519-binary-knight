import Records
open Knight R3 Records
namespace Diagonal
variable {a : Nat → Nat} {B : Nat}
def SparseValues (a : Nat → Nat) (B : Nat) :=
  ∀ K, ∃ k ≥ K, ∃ t, Thin (a t) k B
theorem equivalent (g : Greedy a) :
    (∀ K, ∃ k, K ≤ k ∧ Late a k B) ↔ SparseValues a B := by
  constructor
  · intro l k
    obtain ⟨T,large⟩ := lateLarge g (2^k)
    obtain ⟨t,ht,holes,cap,free⟩ := (quantifiers a B).mp l k T
    have h : Open a k B t := ⟨large t ht,holes,cap,free⟩
    obtain ⟨u,_,thin,_⟩ := realize g h
    exact ⟨k,by omega,u,thin⟩
  · intro s
    apply (quantifiers a B).mpr
    intro k T
    obtain ⟨m,hm⟩ := finiteBound a T
    obtain ⟨j,hj,t,thin⟩ := s (k+m)
    have h := Nat.lt_two_pow_self (n:=j)
    obtain ⟨le,E,cap,ok⟩ := back g thin
    have late : T ≤ t := by
      by_cases e : t<T
      · have := hm t e; omega
      · omega
    exact ⟨t,late,E,cap,fun x hx out => ok x (by omega) out⟩
theorem zero_criterion (h : SparseValues shannon 0) : ∀ v, ∃ n, shannon n = v :=
    all_if_zero ((equivalent shannon_greedy).mpr h)
theorem no_sparse (g : Greedy a)
    (miss : ¬ (∀ K, ∃ k, K ≤ k ∧ Late a k B)) :
    ∃ k, ∀ j ≥ k, ∀ t, ¬ Thin (a t) j B := by
  apply Classical.byContradiction
  intro no
  apply miss
  apply (equivalent g).mpr
  intro K
  apply Classical.byContradiction
  intro no2
  exact no ⟨K,fun j hj t thin => no2 ⟨j,hj,t,thin⟩⟩
end Diagonal
#print axioms Diagonal.equivalent
#print axioms Diagonal.no_sparse
#print axioms Diagonal.zero_criterion
