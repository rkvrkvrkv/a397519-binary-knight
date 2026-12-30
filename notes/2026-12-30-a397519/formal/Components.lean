import Init
namespace Cuts
/-- n is the number of holes on this track in the component.
    s is its span in parity slots. e and z are the two charges. -/
structure Piece where
  n : Nat
  s : Nat
  e : Nat
  z : Nat
  deriving Repr
def Geometry (a : Piece) : Prop :=
  1 ≤ a.n ∧ a.s ≤ 2*(a.n-1) ∧
   ((a.n = 1 ∧ a.e + a.z ≤ 6) ∨
    (2 ≤ a.n ∧ a.e + a.z ≤ 2*a.s + 7) ∨
    (a.n = 2 ∧ ((a.e ≤ 6 ∧ a.z ≤ 7) ∨ (a.e ≤ 7 ∧ a.z ≤ 6))) ∨
    (3 ≤ a.n ∧ a.e ≤ a.s+5 ∧ a.z ≤ a.s+6))
theorem edge (m s e z : Nat) (low : m ≤ 3) (even : m%2=0 ∨ m%2=1)
    (p : e ≤ (m+2*s)/2 + 1 + (if m%2=0 then 2 else 0))
    (q : z ≤ (m+2*s+1)/2 + 1 + (if m%2=1 then 2 else 0)) :
    e+z ≤ 2*s+7 := by
  rcases even with h|h <;> simp [h] at p q <;> omega
theorem piece (a : Piece) (h : Geometry a) : 2*(a.e+a.z) ≤ 13*a.n := by
  unfold Geometry at h
  omega
def charge (l : List Piece) (f : Piece → Nat) := (l.map f).sum
theorem total (l : List Piece) (h : ∀ a ∈ l, Geometry a) :
    2*(charge l Piece.e + charge l Piece.z) ≤ 13*charge l Piece.n := by
  induction l with
  | nil => simp [charge]
  | cons a t ih =>
    have u := piece a (h a (by simp))
    have v := ih (fun x hx => h x (by simp [hx]))
    simp [charge] at v ⊢
    omega
theorem choose (l : List Piece) (h : ∀ a ∈ l, Geometry a)
    (x y : Nat) (hx : x ≤ charge l Piece.e) (hy : y ≤ charge l Piece.z) :
    min x y ≤ (13*charge l Piece.n)/4 := by
  have := total l h
  omega
def pairA : Piece := ⟨2,1,6,7⟩
def pairB : Piece := ⟨2,2,7,6⟩
theorem sharpPair : Geometry pairA ∧ Geometry pairB ∧
    let l := [pairA,pairB]
    min (charge l Piece.e) (charge l Piece.z) = (13*charge l Piece.n)/4 := by
  simp [pairA,pairB,Geometry,charge]
end Cuts
#print axioms Cuts.edge
#print axioms Cuts.choose
#print axioms Cuts.sharpPair

