import Init
namespace Pools
def scale : Nat := 18446744073709551616
def wt (h : Nat) : Nat := if 5 ≤ h then scale^(h-5) else 0
structure Move where
  old : Nat
  new : Nat
  hit : Bool
  deriving Repr
def regular (g : Move) : Prop :=
  (g.old < 5 → g.new ≤ 4) ∧ (5 ≤ g.old → g.new ≤ g.old) ∧
  (5 ≤ g.old → g.hit = false → g.new+1 ≤ g.old)
def cost (g : Move) : Nat := if g.hit then wt g.old else 0
def sum (xs : List Move) (f : Move → Nat) := (xs.map f).sum
def mass (xs : List Move) := sum xs (fun x => wt x.old)
def post (xs : List Move) := sum xs (fun x => wt x.new)
theorem small (h : Nat) (q : h ≤ 4) : wt h = 0 := by
  simp [wt, show ¬5 ≤ h by omega]
theorem grow (h : Nat) (q : 5 ≤ h) : scale * wt h = wt (h+1) := by
  unfold wt
  rw [if_pos q,if_pos (show 5 ≤ h+1 by omega),
      show h+1-5=h-5+1 by omega, Nat.pow_succ,Nat.mul_comm]
theorem mono (a b : Nat) (q : a ≤ b) : wt a ≤ wt b := by
  induction b with
  | zero => have : a=0 := by omega
            simp [this]
  | succ b ih =>
    by_cases h : a = b+1
    · simp [h]
    have hi := ih (by omega)
    by_cases p : 5 ≤ b
    · rw [←grow b p]
      unfold scale
      omega
    · rw [small b (by omega)] at hi
      omega
theorem fee (g : Move) (q : regular g) :
    scale * wt g.new ≤ wt g.old + scale * cost g := by
  rcases q with ⟨low,bound,free⟩
  by_cases h : g.old < 5
  · rw [small g.new (low h)]; simp
  have high : 5 ≤ g.old := by omega
  by_cases hit : g.hit = false
  · by_cases bot : g.new < 5
    · rw [small g.new (by omega)]; simp
    rw [grow g.new (by omega)]
    exact Nat.le_trans (mono _ _ (free high hit)) (by omega)
  · have yes : g.hit = true := by cases b : g.hit <;> simp_all
    have := mono _ _ (bound high)
    simp only [cost, yes, if_true]
    unfold scale
    omega
theorem weighted (xs : List Move) (ok : ∀ g ∈ xs, regular g) :
    scale * post xs ≤ mass xs + scale * sum xs cost := by
  induction xs with
  | nil => simp [post,mass,sum]
  | cons g xs ih =>
    have h := fee g (ok g (by simp))
    have i := ih (fun y hy => ok y (by simp [hy]))
    simp [post,mass,sum,Nat.left_distrib] at i ⊢
    omega
theorem normalized (xs : List Move) (m s : Nat)
    (ok : ∀ g ∈ xs, regular g)
    (size : m ≤ scale * (2*s))
    (pool : m * sum xs cost ≤ 4 * (s * mass xs)) :
    8 * (m * post xs) ≤ 3 * ((16*s) * mass xs) := by
  have h := Nat.mul_le_mul_left m (weighted xs ok)
  have f := Nat.mul_le_mul_right (mass xs) size
  rw [Nat.left_distrib, Nat.mul_left_comm m scale,
      Nat.mul_left_comm m scale] at h
  rw [Nat.mul_assoc, Nat.mul_assoc] at f
  rw [Nat.mul_assoc (16:Nat) s]
  unfold scale at *
  omega
theorem sample :
    let xs := [Move.mk 3 4 true, Move.mk 7 6 false, Move.mk 5 5 true]
    (∀ g ∈ xs, regular g) ∧ mass xs > post xs ∧ 0 < post xs := by
  simp [regular,post,mass,sum,wt,scale]
end Pools
#print axioms Pools.fee
#print axioms Pools.weighted
#print axioms Pools.normalized
#print axioms Pools.sample
