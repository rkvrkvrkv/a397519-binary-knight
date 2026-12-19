import Conditions
import Units
namespace DP

def delta (p q : Nat) (neg : Bool) := if neg then p+q else p-q

structure Row (k p a : Nat) (z : Nat × Nat) : Prop where
  qpos : 0 < z.1
  qlt : z.1 < p
  cpos : 0 < z.2
  clt : z.2 < a
  podd : p%2 = 1
  qodd : z.1%2 = 1
  apar : a%2 = z.2%2
  top : Word k (p*a)
  left : Word k (z.1*a)
  right : Word k (p*z.2)
  bot : Word k (z.1*z.2)

def leftBits (a : Nat) (z : Nat × Nat) := bits (z.1*a)
def rightBits (p : Nat) (z : Nat × Nat) := bits (p*z.2)

end DP
