import Cross
open Knight Cross
namespace Closure21
variable {a : Nat → Nat} {n i k : Nat} {D : Mask}

/-- All low positions are on the half-line, including column zero. -/
def cover (D : Mask) (i p q : Nat) : Prop :=
  ∀ j, gap j i=p → ∃ z, D z ∧ gap j z=q

def clear (D : Mask) (i p : Nat) : Prop := ∀ j, gap j i=p → ¬D j
def out (d : Nat) (D : Mask) (i : Nat) : Prop :=
  match d with
  | 0 => cover D i 1 1 ∧ cover D i 2 2
  | 1 => clear D i 2 ∧ cover D i 1 2
  | 2 => clear D i 1 ∧ cover D i 2 2
  | 3 => cover D i 1 2 ∧ cover D i 2 1
  | _ => False

theorem single (g : Greedy a) {d : Nat} (h : out d (Z a n) i) :
    Free a (n+d) i := by
  intro r hr j z attack
  match d with
  | 0 =>
    simp only [out] at h
    rcases attack with ⟨eq,e⟩|⟨eq,e⟩
    · obtain ⟨l,u,b⟩ := h.2 j e
      exact legal g u r (by omega) j z (.inl ⟨by omega,b⟩)
    · obtain ⟨l,u,b⟩ := h.1 j e
      exact legal g u r (by omega) j z (.inr ⟨by omega,b⟩)
  | 1 =>
    simp only [out] at h
    rcases attack with ⟨eq,e⟩|⟨eq,e⟩
    · have h0 : r=n := by omega
      subst r
      exact h.1 j e z
    · obtain ⟨l,u,b⟩ := h.2 j e
      exact legal g u r (by omega) j z (.inl ⟨by omega,b⟩)
  | 2 =>
    simp only [out] at h
    rcases attack with ⟨eq,e⟩|⟨eq,e⟩
    · obtain ⟨l,u,b⟩ := h.2 j e
      exact legal g z n (by omega) l u (.inl ⟨by omega,by unfold gap at *; omega⟩)
    · have h0 : r=n := by omega
      subst r
      exact h.1 j e z
  | 3 =>
    simp only [out] at h
    rcases attack with ⟨eq,e⟩|⟨eq,e⟩
    · obtain ⟨l,u,b⟩ := h.2 j e
      exact legal g z n (by omega) l u (.inr ⟨by omega,by unfold gap at *; omega⟩)
    · obtain ⟨l,u,b⟩ := h.1 j e
      exact legal g z n (by omega) l u (.inl ⟨by omega,by unfold gap at *; omega⟩)
  | _+4 => exact h

theorem liftOutput (g : Greedy a) (r : Recurs a k D) {d l : Nat} {E : Mask}
    (inside : ∀ i, D i → i<k)
    (test : ∀ i, E i → out d D i) : Recurs a l E := by
  intro T
  obtain ⟨n,hn,z⟩ := realize g r T
  have eq : Z a n = D := by
    funext j
    apply propext
    exact (z j).trans ⟨fun u => u.2,fun hj => ⟨inside j hj,hj⟩⟩
  refine ⟨n+d,by omega,fun i _ h => single g ?_⟩
  rw [eq]
  exact test i h

theorem relay {D E F : Mask} {j l : Nat}
    (recD : Recurs shannon k D)
    (finD : ∀ i, D i → i<k) (finE : ∀ i, E i → i<j)
    (e : ∀ i, E i → out 1 D i)
    (f : ∀ i, F i → out 1 E i) : Recurs shannon l F := by
  have re : Recurs shannon j E := liftOutput shannon_greedy recD finD e
  exact liftOutput shannon_greedy re finE f

/- The signed counter of the lifting certificate. The left edge uses
   its own three finite states. At saturation -8 parity can be forgotten. -/
def ahead (a b : Int) := a ≤ b ∧ (a = -8 ∨ a%2=b%2)
def hit (v : Int) := max (-1) (if v%2 = 0 then v-1 else v+6)
def skip (v : Int) := max (-8) (v-1)

theorem monotone {a b : Int} (e : ahead a b) :
    ahead (hit a) (hit b) ∧ ahead (skip a) (skip b) := by
  unfold ahead hit skip at *
  split <;> split <;> omega

theorem roundUp {x y u v s : Int} (lower : ahead u v)
    (step : v<y-12) (legal : y≤x+s) :
    let w := y-12+(v-y+12)%2
    ahead u w ∧ y-12 ≤ w ∧ w ≤ y+12 ∧ w ≤ x+s-2 := by
  unfold ahead at *
  dsimp
  omega

theorem largeCases {x h s : Int} (hx : x≥26) (hh : -12≤h ∧ h≤12)
    (hs : s≥26) :
    (hit (x+h) = if (x+h)%2=0 then x+h-1 else x+h+6) ∧
    skip (x+h) = x+h-1 ∧ hit (x+h) ≤ x+s-2 ∧ skip (x+h) ≤ x+s-2 := by
  unfold hit skip
  split <;> omega
end Closure21
#print axioms Closure21.single
#print axioms Closure21.liftOutput
#print axioms Closure21.relay
#print axioms Closure21.monotone
#print axioms Closure21.roundUp
#print axioms Closure21.largeCases
