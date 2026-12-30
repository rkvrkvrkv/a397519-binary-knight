import Cross
open Knight Cross
namespace Fork
abbrev E (a : Nat → Nat) (D : Mask) := ∀ k, Recurs a k D
def d012 (i : Nat) := 3 ≤ i
def d123 (i : Nat) := i=0 ∨ 4 ≤ i
def d12 (i : Nat) := i=0 ∨ 3 ≤ i
def d024 (i : Nat) := i≠0 ∧ i≠2 ∧ i≠4
def d135 (i : Nat) := i≠1 ∧ i≠3 ∧ i≠5
variable {a : Nat → Nat}
theorem imageA (i : Nat) (h : d123 i) : Image d012 i := by
  intro d hd y eq
  refine ⟨y+(3-d),?_,?_⟩ <;> simp only [d123,d012,gap] at * <;> omega
theorem imageB (i : Nat) (h : d135 i) : Image d024 i := by
  intro d hd y eq
  by_cases b : d024 (y+(3-d))
  · exact ⟨y+(3-d),b,by unfold gap; omega⟩
  refine ⟨y-(3-d),?_,?_⟩ <;> unfold d135 d024 gap at * <;> omega
theorem via (g : Greedy a) {D F : Mask} (h : E a D)
    (imp : ∀ i, F i → Image D i) : E a F := by
  intro k T
  obtain ⟨t,ht,m⟩ := transfer g (k:=k) (h (k+3)) T
  exact ⟨t,ht,fun i hi z => m i hi (imp i z)⟩

def OpenAt (a : Nat → Nat) (t k : Nat) (D : Mask) :=
  ∀ i < k, D i → Free a t i

theorem forkAt (g : Greedy a) (t k : Nat)
    (x : ∀ i, i<k+6 → d123 i → Z a (t+2) i) :
    OpenAt a (t+2) k d12 ∨ OpenAt a (t+2) k d135 ∨
    OpenAt a (t+5) k d024 := by
  have lm (y : Nat) (yl : y<k+3) (z : Z a (t+1) y) : y≤1 := by
    by_cases h : 2≤y
    · exact False.elim (oneApart g z (x (y+2) (by omega) (.inr (by omega))) (.inl rfl))
    omega
  have lp (y : Nat) (yl : y<k+3) (z : Z a (t+3) y) : y≤1 := by
    by_cases h : 2≤y
    · exact False.elim (oneApart g (x (y+2) (by omega) (.inr (by omega))) z (.inr rfl))
    omega
  have up (y : Nat) (yl : y<k+3) (z : Z a (t+4) y) : y=0 ∨ y=2 := by
    by_cases h : 3≤y
    · exact False.elim (twoApart g (x (y+1) (by omega) (.inr (by omega))) z (.inr rfl))
    by_cases he : y=1
    · exact False.elim (twoApart g (x 0 (by omega) (.inl rfl)) z (.inl (by omega)))
    omega
  have um (y : Nat) (yl : y<k+3) (z : Z a t y) : y=0 ∨ y=2 := by
    by_cases h : 3≤y
    · exact False.elim (twoApart g z (x (y+1) (by omega) (.inr (by omega))) (.inl rfl))
    by_cases he : y=1
    · exact False.elim (twoApart g z (x 0 (by omega) (.inl rfl)) (.inr (by omega)))
    omega
  by_cases zero : Z a (t+1) 0
  · by_cases one : Z a (t+1) 1
    · right; right
      intro i hi di r hr y hy atk
      unfold d024 at di
      rcases atk with ⟨eq,d⟩|⟨eq,d⟩
      · have : r=t+4 := by omega
        subst r
        unfold gap at d
        have := up y (by omega) hy
        omega
      · have : r=t+3 := by omega
        subst r
        unfold gap at d
        have := lp y (by omega) hy
        by_cases h : y=0
        · exact twoApart g one hy (.inr (by omega))
        · exact twoApart g zero hy (.inl (by omega))
    · left
      intro i hi di r hr y hy atk
      unfold d12 at di
      rcases atk with ⟨eq,d⟩|⟨eq,d⟩
      · have : r=t+1 := by omega
        subst r
        unfold gap at d
        have := lm y (by omega) hy
        have : y=1 := by omega
        exact one (this ▸ hy)
      · have : r=t := by omega
        subst r
        unfold gap at d
        have := um y (by omega) hy
        exact oneApart g hy zero (.inr (by omega))
  · right; left
    intro i hi di r hr y hy atk
    unfold d135 at di
    rcases atk with ⟨eq,d⟩|⟨eq,d⟩
    · have : r=t+1 := by omega
      subst r
      unfold gap at d
      have := lm y (by omega) hy
      have : y=0 := by omega
      exact zero (this ▸ hy)
    · have : r=t := by omega
      subst r
      unfold gap at d
      have := um y (by omega) hy
      omega

theorem absent {D : Mask} (h : ¬ E a D) :
    ∃ k T, ∀ t ≥ T, ¬OpenAt a t k D := by
  apply Classical.byContradiction
  intro no
  apply h
  intro k T
  apply Classical.byContradiction
  intro bad
  exact no ⟨k,T,fun t ht ok => bad ⟨t,ht,ok⟩⟩

theorem branch (g : Greedy a) (h : E a d123) : E a d12 ∨ E a d135 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨i,u,U⟩ := absent (D:=d12) (fun e => no (.inl e))
  obtain ⟨j,v,V⟩ := absent (D:=d135) (fun e => no (.inr e))
  obtain ⟨k,w,W⟩ := absent (D:=d024) (fun e => no (.inr (via g e imageB)))
  obtain ⟨n,hn,exactn⟩ := realize g (h (i+j+k+6)) (u+v+w+2)
  have he : n=n-2+2 := by omega
  have x (l : Nat) (hl : l<i+j+k+6) (p : d123 l) : Z a (n-2+2) l := by
    rw [←he]; exact (exactn l).mpr ⟨hl,p⟩
  rcases forkAt g (n-2) (i+j+k) x with p|p|p
  · exact U _ (by omega : u≤n-2+2) (fun b hb => p b (by omega))
  · exact V _ (by omega : v≤n-2+2) (fun b hb => p b (by omega))
  · exact W _ (by omega : w≤n-2+5) (fun b hb => p b (by omega))
theorem trueFork (h : E shannon d012) : E shannon d12 ∨ E shannon d135 :=
  branch shannon_greedy (via shannon_greedy h imageA)
theorem words {D : Mask} (g : Greedy a) (h : E a D) (v : Nat)
    (s : ∀ i, ZeroBit v i → D i) : ∃ t, a t=v := by
  apply occursWhenFree g
  intro T
  obtain ⟨t,ht,f⟩ := h (v.log2+1) T
  exact ⟨t,ht,fun i hi => f i (Nat.lt_succ_of_le hi.1) (s i hi)⟩
theorem progression (h : E shannon d012) (n : ¬E shannon d135) (v : Nat)
    (hv : ∀ i, ZeroBit v i → d12 i) : ∃ t, shannon t = v :=
  words shannon_greedy ((trueFork h).resolve_right n) v hv
end Fork
#print axioms Fork.imageA
#print axioms Fork.imageB
#print axioms Fork.forkAt
#print axioms Fork.trueFork
#print axioms Fork.progression

