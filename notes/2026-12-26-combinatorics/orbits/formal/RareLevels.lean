import Std
/- The weighted level calculation in README.md.
   A list of capacities starts at level zero. Each level is nonempty.
   A selection is its list of occupied places, in the same order. -/
namespace RareLevels
inductive Fits : List Nat → List Nat → Prop where
 | nil : Fits [] []
 | cons {c x : Nat} {cs xs : List Nat} (hc : 0 < c) (hx : x ≤ c)
        (rest : Fits cs xs) : Fits (c :: cs) (x :: xs)

def mass : List Nat → Nat
 | [] => 0
 | _ :: xs => xs.sum + mass xs

def need : List Nat → Nat → Nat
 | [], _ => 0
 | c :: cs, n => (n-c) + need cs (n-c)

theorem need_mono (cs : List Nat) {a b : Nat} (h : a ≤ b) :
    need cs a ≤ need cs b := by
  induction cs generalizing a b with
  | nil => simp [need]
  | cons c cs ih =>
    have h' : a-c ≤ b-c := by omega
    exact Nat.add_le_add h' (ih h')

theorem bound {cs xs : List Nat} (h : Fits cs xs) :
    need cs xs.sum ≤ mass xs := by
  induction h with
  | nil => simp [need,mass]
  | @cons c x cs xs hc hx rest ih =>
    have h' : (x + xs.sum) - c ≤ xs.sum := by omega
    exact Nat.add_le_add h' (Nat.le_trans (need_mono cs h') ih)

theorem lower_one {cs xs : List Nat} (h : Fits cs xs)
    (above : need cs xs.sum < mass xs) :
    ∃ ys, Fits cs ys ∧ ys.sum = xs.sum ∧ mass ys + 1 = mass xs := by
  induction h with
  | nil => simp [mass] at above
  | @cons c x cs xs hc hx rest ih =>
    simp only [need,mass,List.sum_cons] at above
    by_cases deep : need cs xs.sum < mass xs
    · obtain ⟨ys,hy,sy,my⟩ := ih deep
      refine ⟨x :: ys, .cons hc hx hy, ?_, ?_⟩
      · simp [sy]
      · simp only [mass,sy]
        omega
    have low := bound rest
    have diff : x + xs.sum - c < xs.sum := by
      apply Classical.byContradiction
      intro nf
      have eq : x + xs.sum - c = xs.sum := by omega
      rw [eq] at above
      omega
    have spare : x+1 ≤ c := by omega
    cases rest with
    | nil => simp at diff
    | @cons b y bs ys hb hy hys =>
      simp only [List.sum_cons] at diff
      have positive : 0 < y := by
        apply Classical.byContradiction
        intro nf
        have eq : y = 0 := by omega
        simp only [need,mass,List.sum_cons,eq,Nat.zero_add] at deep
        have cm := need_mono bs (show ys.sum - b ≤ ys.sum by omega)
        have cl := bound hys
        omega
      refine ⟨(x+1) :: (y-1) :: ys,
          .cons hc spare (.cons hb (by omega) hys), ?_, ?_⟩
      · simp only [List.sum_cons]
        omega
      · simp only [mass,List.sum_cons]
        omega

theorem interval {cs xs : List Nat} (h : Fits cs xs) (w : Nat)
    (lo : need cs xs.sum ≤ w) (hi : w ≤ mass xs) :
    ∃ ys, Fits cs ys ∧ ys.sum = xs.sum ∧ mass ys = w := by
  suffices general : ∀ t : Nat, ∀ zs : List Nat,
      Fits cs zs → zs.sum = xs.sum → mass zs = w+t →
      ∃ ys, Fits cs ys ∧ ys.sum = xs.sum ∧ mass ys = w by
    exact general (mass xs - w) xs h rfl (by omega)
  intro t
  induction t with
  | zero =>
    intro zs hz s m
    exact ⟨zs,hz,s,by omega⟩
  | succ t ih =>
    intro zs hz s m
    have above : need cs zs.sum < mass zs := by rw [s]; omega
    obtain ⟨ys,hy,sy,my⟩ := lower_one hz above
    exact ih ys hy (sy.trans s) (by omega)

theorem minimum {cs xs : List Nat} (h : Fits cs xs) :
    ∃ ys, Fits cs ys ∧ ys.sum = xs.sum ∧ mass ys = need cs xs.sum :=
  interval h _ (Nat.le_refl _) (bound h)

-- The count of chosen words with at most h rare letters is bounded by the
-- sum of the first h+1 levels. This is the expression used in README.md.
def shortfall (n used : Nat) : List Nat → Nat
 | [] => 0
 | c :: cs => n - (used + c) + shortfall n (used + c) cs

theorem quota (n used : Nat) (cs : List Nat) :
    need cs (n-used) = shortfall n used cs := by
  induction cs generalizing used with
  | nil => rfl
  | cons c cs ih =>
    simp only [need,shortfall,Nat.sub_sub]
    rw [ih]

#print axioms interval
#print axioms minimum
#print axioms quota
end RareLevels

