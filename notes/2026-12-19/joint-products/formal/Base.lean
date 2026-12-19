import Init
namespace DP

def Codes {α : Type} (S : α → Prop) (n : Nat) : Prop :=
  ∃ f : α → Nat, (∀ x, S x → f x < n) ∧ ∀ x y, S x → S y → f x = f y → x = y

def Agree {α : Type} (v : α → Nat → Bool) (x y : α) (m : Nat) : Prop :=
  ∀ i, i < m → v x i = v y i

def Word (k x : Nat) : Prop := x < 4^k ∧ ∀ i, i < k → 2 ≤ x / 4^i % 4
def bits (x i : Nat) : Bool := decide (x / 4^i % 4 = 3)
end DP
