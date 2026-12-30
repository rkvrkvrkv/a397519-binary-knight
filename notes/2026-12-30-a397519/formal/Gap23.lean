import Init
namespace Gap23

/-- Distances measured in physical columns. Zero is a merged gap.
    The input is even. A double obstruction at six has just one cause. -/
def move (d : Nat) (hit : Bool) : Nat :=
  if d ≤ 4 then 0 else if hit then (if d = 6 then 8 else d) else d-2

theorem places (a x y : Nat) (hx : x+3 ≤ a) (hy : a+3 ≤ y) :
    ((a = x+1+2 ∨ a+2 = x+1) ↔ a=x+3) ∧
    ((a = y-1+2 ∨ a+2 = y-1) ↔ a+3=y) ∧
    ((a=x+3 ∧ a+3=y) ↔ y=x+6) := by omega

theorem endpoints (x y v : Nat) (lo : x+4 ≤ v) (hi : v+4 ≤ y)
    (bound : y ≤ x+8) : y=x+8 ∧ v=x+4 := by omega

theorem run (x y a b : Nat) (h : x+2 = y)
    (left : a+3=x) (right : b=y+3)
    (sep : a+9 ≤ b ∨ b+9 ≤ a) : False := by omega

theorem monotone (d D : Nat) (b : Bool) (bound : d ≤ D) (large : 8 ≤ D) :
    move d b ≤ D := by
  unfold move
  repeat' first | omega | split

theorem survivor (d D : Nat) (b : Bool) (bound : d ≤ D)
    (h : 8 ≤ D) (surv : move d b = D) : b=true := by
  cases b
  · simp [move] at surv
    split at surv <;> omega
  · rfl

theorem reduced (d D : Nat) (b c : Bool) (h : 10 ≤ D)
    (par : d=D ∨ d+2 ≤ D) (avoid : move d b = D → c=false) :
    move (move d b) c ≤ D-2 := by
  by_cases eq : move d b = D
  · rw [avoid eq,eq]
    simp [move,show ¬ D ≤ 4 by omega]
  · have u : move d b ≤ D-2 := by
      by_cases h1 : d ≤ 4
      · simp [move,h1]
      by_cases h2 : b = true
      · by_cases h3 : d = 6
        · simp [move,h2,h3] at * <;> omega
        · simp [move,h1,h2,h3] at eq ⊢
          omega
      · simp [move,h1,h2]
        omega
    exact monotone _ _ _ u (by omega)

def events (l : List (Nat × Bool)) (f : Nat → Bool → Nat) : Nat :=
   (l.map (fun x => f x.1 x.2)).sum

def fees (l : List (Nat × Bool)) : Nat := events l (fun _ b => if b then 1 else 0)
def stayed (l : List (Nat × Bool)) (D : Nat) : Nat :=
   events l (fun d b => if move d b = D then 1 else 0)

theorem charge (l : List (Nat × Bool)) (D : Nat) (h : 8 ≤ D)
    (hi : ∀ a ∈ l, a.1 ≤ D) : stayed l D ≤ fees l := by
  induction l with
  | nil => simp [stayed,fees,events]
  | cons a t ih =>
    obtain ⟨d,b⟩ := a
    have q := ih (fun z hz => hi z (by simp [hz]))
    have bd : d ≤ D := hi (d,b) (by simp)
    have pt : (if move d b = D then 1 else 0) ≤ (if b then 1 else 0) := by
      split
      · rename_i e; rw [survivor d D b bd h e]; decide
      · exact Nat.zero_le _
    simpa [stayed,fees,events] using Nat.add_le_add pt q

theorem short (l : List (Nat × Bool)) (A : Nat) (hi : ∀ a ∈ l, a.1 ≤ 8)
    (hit : fees l ≤ A) : stayed l 8 ≤ A := Nat.le_trans (charge l 8 (by decide) hi) hit

theorem remove (l : List (Nat × Bool)) (A D : Nat) (h : 8 ≤ D)
    (hi : ∀ a ∈ l, a.1 ≤ D) (hit : fees l ≤ A) :
    2 * stayed l D ≤ 2 * A := by have p := charge l D h hi; omega

theorem base (w u H : Nat) (a : w ≤ 18*u) (b : u ≤ 2^19*(9*H)) :
    w ≤ 2^28 * H := by omega

theorem nextCost (w u H R : Nat) (h : H ≤ R) (a : w ≤ 18*u)
    (b : u ≤ 128*(H+144*(H+2*R))) : w ≤ 2^22 * R := by omega

theorem smallPool (u v H R a : Nat) (thin : v ≤ 2*a+18*u)
    (bound : u ≤ 4*(H+2*R)) : v ≤ 2*a+72*(H+2*R) := by omega

example : move (move 6 true) false = 6 ∧ move 6 true = 8 := by decide
example : move (move 12 true) true = 12 := by decide
example : stayed [(8,true),(6,true),(8,false),(4,false)] 8 = 2 := by decide

end Gap23

#print axioms Gap23.places
#print axioms Gap23.endpoints
#print axioms Gap23.run
#print axioms Gap23.monotone
#print axioms Gap23.survivor
#print axioms Gap23.reduced
#print axioms Gap23.charge
#print axioms Gap23.short
#print axioms Gap23.remove
#print axioms Gap23.base
#print axioms Gap23.nextCost
#print axioms Gap23.smallPool


