import Init
namespace Endpoint
/- P may contain undeclared extra starts. Each occupied cell retains
    one representative. Full extremes are only required for the neighbours
    of a cell empty of retained representatives. -/
variable {P S : Nat → Prop} {cell : Nat → Nat}
def served (cell : Nat → Nat) (P S : Nat → Prop) : Prop :=
  ∀ x, P x → ∃ z, S z ∧ cell z=cell x
def edges (cell : Nat → Nat) (P S : Nat → Prop) : Prop :=
  ∀ x, P x → ∀ m, (cell x + 1=m ∨ m+1=cell x) →
    (∀ y, cell y=m → ¬S y) →
    ∃ l r, S l ∧ S r ∧ l ≤ x ∧ x ≤ r ∧ cell l=cell x ∧ cell r=cell x
theorem long {a b : Nat}
    (mono : ∀ i j, i ≤ j → cell i ≤ cell j)
    (wide : cell a + 2 ≤ cell b)
    (one : served cell P S) (both : edges cell P S)
    (gap : ∀ i, a < i → i < b → ¬S i) :
    ∀ x, a < x → x < b → ¬P x := by
  intro x ax xb px
  have empty : ∀ m, cell a < m → m < cell b → ∀ y, cell y=m → ¬ S y := by
    intro m am mb y ym
    apply gap
    · by_cases e : y ≤ a
      · have := mono y a e; omega
      · omega
    · by_cases e : b ≤ y
      · have := mono b y e; omega
      · omega
  have lo := mono a x (by omega)
  have hi := mono x b (by omega)
  by_cases e : cell x = cell a
  · obtain ⟨_,r,_,rs,_,xr,_,rc⟩ :=
      both x px (cell x+1) (.inl rfl) (empty _ (by omega) (by omega))
    have rb : r < b := by
      by_cases h : b ≤ r
      · have := mono b r h; omega
      · omega
    exact gap r (by omega) rb rs
  by_cases f : cell x = cell b
  · obtain ⟨l,_,ls,_,lx,_,lc,_⟩ :=
      both x px (cell x-1) (.inr (by omega)) (empty _ (by omega) (by omega))
    have al : a < l := by
      by_cases h : l ≤ a
      · have := mono l a h; omega
      · omega
    exact gap l al (by omega) ls
  obtain ⟨z,sz,cz⟩ := one x px
  exact empty (cell x) (by omega) (by omega) z cz sz

/-- Prefix accounting in integer exponents. A list replacement gains
    at least A bits. A completed batch can cost a nonuniform fee. -/
theorem ledger (A n : Nat) (mass fee restarts : Nat → Nat)
    (start : restarts 0=0 ∧ fee 0=0)
    (transition : ∀ i, i<n →
      (restarts (i+1)=restarts i+1 ∧ fee (i+1)=fee i ∧
        mass i+A ≤ mass (i+1)) ∨
      (restarts (i+1)=restarts i ∧ mass i+fee i ≤ mass (i+1)+fee (i+1))) :
    mass 0 + A*restarts n ≤ mass n + fee n := by
  induction n with
  | zero => simp [start.1,start.2]
  | succ n ih =>
    have prev := ih (fun i h => transition i (by omega))
    rcases transition n (by omega) with ⟨q,f,d⟩ | ⟨q,d⟩
    · rw [q,Nat.mul_succ]; omega
    · rw [q]; omega

/-- A limit of this pair of numerical requirements, not of the sequence. -/
theorem ceiling {D v H m : Nat} (hd : 0 < D)
    (grid : D ≤ v*m) (trials : m ≤ v) (protection : H*v ≤ D) :
    H*H ≤ D := by
  have vv : D ≤ v*v := Nat.le_trans grid (Nat.mul_le_mul_left v trials)
  have pos : 0<v := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le hd vv)
  have hv : H ≤ v := Nat.le_of_mul_le_mul_right (Nat.le_trans protection vv) pos
  exact Nat.le_trans (Nat.mul_le_mul_left H hv) protection

theorem reach (H K : Nat) :
    let v := K*H
    let D := v*v
    H*v*K = D ∧ D ≤ v*v := by
  dsimp
  rw [Nat.mul_assoc, Nat.mul_comm (K*H) K, ←Nat.mul_assoc, Nat.mul_comm H K]
  exact ⟨rfl,Nat.le_refl _⟩

example : served (fun x => x/10) (fun _ => True) (fun z => z%10=0) := by
  intro x _
  refine ⟨10*(x/10),?_,?_⟩
  · omega
  · dsimp; omega
example : (400:Nat)*400≤160000 := by decide
#print axioms long
#print axioms ledger
#print axioms ceiling
#print axioms reach
end Endpoint

