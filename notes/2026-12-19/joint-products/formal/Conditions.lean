import Base
namespace DP

/-- Each pair is sorted internally. The greater maximum goes first.
The two middle numbers are allowed to coincide. -/
def Collision (k : Nat) (r : Nat × Nat × Nat × Nat) : Prop :=
  Word k r.1 ∧ Word k r.2.1 ∧ Word k r.2.2.1 ∧ Word k r.2.2.2 ∧
  r.2.2.2 < r.2.2.1 ∧ r.2.2.1 ≤ r.2.1 ∧ r.2.1 < r.1 ∧ r.1 * r.2.2.2 = r.2.1 * r.2.2.1

end DP
