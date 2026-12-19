import Base
namespace DP.Gen

def Allowed (b d e k x : Nat) : Prop :=
  b^(k-1) ≤ x ∧ x < b^k ∧ ∀ i, i < k → x / b^i % b = d ∨ x / b^i % b = e

def Clean (b d e k x : Nat) : Prop :=
  (x < b^k ∧ ∀ i, i < k → x / b^i % b = d ∨ x / b^i % b = e) ∧ ¬b ∣ x

def Collision (b d e k : Nat) (r : Nat × Nat × Nat × Nat) : Prop :=
  Allowed b d e k r.1 ∧ Allowed b d e k r.2.1 ∧ Allowed b d e k r.2.2.1 ∧ Allowed b d e k r.2.2.2 ∧
  r.2.2.2 < r.2.2.1 ∧ r.2.2.1 ≤ r.2.1 ∧ r.2.1 < r.1 ∧ r.1 * r.2.2.2 = r.2.1 * r.2.2.1

def CleanCollision (b d e k : Nat) (r : Nat × Nat × Nat × Nat) : Prop :=
  Clean b d e k r.1 ∧ Clean b d e k r.2.1 ∧ Clean b d e k r.2.2.1 ∧ Clean b d e k r.2.2.2 ∧
  r.2.2.2 < r.2.2.1 ∧ r.2.2.1 ≤ r.2.1 ∧ r.2.1 < r.1 ∧ r.1 * r.2.2.2 = r.2.1 * r.2.2.1

def bits (b e x i : Nat) : Bool := decide (x / b^i % b = e)
def num (a c : Nat) := c / Nat.gcd a c
def den (a c : Nat) := a / Nat.gcd a c
def delta (p q : Nat) (neg : Bool) := if neg then p+q else p-q
structure Row (b d e k p a : Nat) (z : Nat × Nat) : Prop where
  qpos : 0 < z.1
  qlt : z.1 < p
  cpos : 0 < z.2
  clt : z.2 < a
  punit : Nat.gcd p b = 1
  qunit : Nat.gcd z.1 b = 1
  nunit : Nat.gcd (num a z.2) b = 1
  dunit : Nat.gcd (den a z.2) b = 1
  ratio : den a z.2 * z.2 = num a z.2 * a
  sign : p%b=z.1%b ∨ b ∣ p+z.1
  top : Clean b d e k (p*a)
  left : Clean b d e k (z.1*a)
  right : Clean b d e k (p*z.2)
  bot : Clean b d e k (z.1*z.2)

def leftBits (b e a : Nat) (z : Nat × Nat) := bits b e (z.1*a)
def rightBits (b e p : Nat) (z : Nat × Nat) := bits b e (p*z.2)

end DP.Gen
