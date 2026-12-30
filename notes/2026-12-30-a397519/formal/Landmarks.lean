import Init
namespace Landmarks

/-- After a simultaneous right-oriented shift all right children are kept.
    A left child may be discarded only when displaced by the start seven
    columns below its own parent. Distances include the endpoint. -/
def near (x y r : Nat) : Prop := x ≤ y+r ∧ y ≤ x+r
def right (P : Nat → Prop) (y : Nat) : Prop :=
  (∃ x, P x ∧ y=x+1) ∨ (P (y+1) ∧ ¬∃ z, P z ∧ z+7=y+1)

theorem shrink {P : Nat → Prop} {x z r : Nat} (hr : 8 ≤ r)
    (hx : P x) (hz : near x z r) : ∃ y, right P y ∧ near y z (r-1) := by
  unfold near at *
  by_cases e : x+1 ≤ z+(r-1)
  · exact ⟨x+1, .inl ⟨x,hx,rfl⟩, by omega⟩
  have E : x-1+1=x := by omega
  by_cases a : ∃ w, P w ∧ w+7=x
  · obtain ⟨w,hw,eq⟩ := a
    exact ⟨w+1,.inl ⟨w,hw,rfl⟩,by omega⟩
  · exact ⟨x-1,.inr (by rw [E]; exact ⟨hx,a⟩),by omega⟩

theorem separation {P : Nat → Prop} {x y : Nat}
    (h : ∀ a, P a → ∀ b, P b → a ≤ b → b < a+7 → a%2=b%2)
    (hx : right P x) (hy : right P y) (le : x ≤ y) (lt : y < x+7) :
    x%2=y%2 := by
  rcases hx with ⟨a,ha,ae⟩ | ⟨ha,hna⟩ <;> rcases hy with ⟨b,hb,be⟩ | ⟨hb,hnb⟩
  · have := h a ha b hb (by omega) (by omega)
    omega
  · by_cases d : y+1 < a+7
    · have := h a ha (y+1) hb (by omega) d
      omega
    · by_cases f : y+1=a+7
      · exact False.elim (hnb ⟨a,ha,f.symm⟩)
      · omega
  · by_cases d : x+1≤b
    · have := h (x+1) ha b hb d (by omega)
      omega
    · have := h b hb (x+1) ha (by omega) (by omega)
      omega
  · have := h (x+1) ha (y+1) hb (by omega) (by omega)
    omega

/-- Pointwise version of the choice of a proper representative to the
    left of an unwanted marker. -/
theorem squeeze {x R g : Nat} {P : Nat → Prop}
    (inside : 2*R ≤ x) (slack : 2*g ≤ R)
    (cover : ∃ y, P y ∧ near y (x-R-g) g) :
    ∃ y, P y ∧ x ≤ y+2*R ∧ y+R ≤ x := by
  obtain ⟨y,h,hy⟩ := cover
  unfold near at hy
  exact ⟨y,h,by omega⟩

def spaced (d lower : Nat) : List Nat → Prop
 | [] => True
 | a::l => lower ≤ a ∧ spaced d (a+d) l

def alternating (p : Nat) : List Nat → Prop
 | [] => True
 | a::l => a%2=p ∧ alternating (1-p) l

theorem extract {R p : Nat} {P W : Nat → Prop}
    (par : p≤1) (pw : ∀ x, W x → x%2=1-p)
    (pp : ∀ y, P y → y%2=p)
    (cover : ∀ x, W x → ∃ y, P y ∧ x ≤ y+2*R ∧ y+R ≤ x)
    (xs : List Nat) (lower : Nat)
    (sx : spaced (5*R) (lower+2*R) xs) (hw : ∀ x ∈ xs, W x) :
    ∃ ys : List Nat, ys.length = 2*xs.length ∧ spaced R lower ys ∧
       alternating p ys ∧ ∀ z ∈ ys, P z ∨ W z := by
  induction xs generalizing lower with
  | nil => exact ⟨[],rfl,by trivial,by trivial,by simp⟩
  | cons x xs ih =>
    obtain ⟨hx,sx⟩ := (show lower+2*R ≤ x ∧ spaced (5*R) (x+5*R) xs from sx)
    have wx := hw x (by simp)
    obtain ⟨y,py,yl,yh⟩ := cover x wx
    obtain ⟨zs,len,sep,alt,adm⟩ := ih (x+3*R) (by rwa [show x+3*R+2*R=x+5*R by omega])
       (fun z hz => hw z (by simp [hz]))
    refine ⟨y::x::zs,by simp [len]; omega,?_,?_,?_⟩
    · have red : ∀ (u : List Nat) m n, m ≤ n → spaced R n u → spaced R m u := by
        intro u m n le h
        cases u with
        | nil => trivial
        | cons a t => exact ⟨Nat.le_trans le h.1,h.2⟩
      exact ⟨by omega,yh,red zs (x+R) (x+3*R) (by omega) sep⟩
    · have eq : 1-(1-p)=p := by omega
      simp only [alternating,eq]
      exact ⟨pp y py,pw x wx,alt⟩
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with h|h|h
      · exact .inl (h.symm ▸ py)
      · exact .inr (h.symm ▸ wx)
      · exact adm z h

/-- With the right colour fixed the first retained start decodes an even cut. -/
theorem cut {a b s : Nat} (ha : a%2=0) (hb : b%2=0)
   (x : s=a+5 ∨ s=a+6) (y : s=b+5 ∨ s=b+6) : a=b := by omega

theorem margin (n : Nat) (q : Nat) (hq : 2^12 ≤ q) :
    2^n*2^(11*n) ≤ q^n := by
  rw [← Nat.pow_add, show n+11*n=12*n by omega, Nat.pow_mul]
  exact Nat.pow_le_pow_left hq n

#check shrink
#check separation
#check squeeze
#check extract
#check cut
#check margin
#print axioms shrink
#print axioms separation
#print axioms squeeze
#print axioms extract
#print axioms cut
#print axioms margin
end Landmarks
