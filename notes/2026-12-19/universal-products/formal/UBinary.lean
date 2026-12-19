import URateCuts

/-! The boundary b = 2. A positive fraction of the table has
alternative representations, and all three root limits equal four. -/
namespace DP.Gen.Binary

def L (k : Nat) := loss (pairs 2 0 1 k)
def M (k : Nat) := ambiguous (pairs 2 0 1 k)

private theorem full {x n : Nat} (h : 16*2^n ≤ x) (h' : x < 32*2^n) :
    Allowed 2 0 1 (5+n) x := by
  refine ⟨?_,?_,?_⟩
  · rw [show 5+n-1=4+n by omega,Nat.pow_add]; exact h
  · rw [Nat.pow_add]; exact h'
  · intro i _
    omega

/-- Two disjoint blocks of inputs to multiplication by 3/2.
At least one member of each disjoint matching edge contributes to loss. -/
theorem loss_lower (n : Nat) : 4^n ≤ L (5+n) := by
  let t := 2^n
  have ht : 0 < t := Nat.pow_pos (by decide)
  obtain ⟨_,_,S,code,_,ep⟩ := Comparison.partition (pairs 2 0 1 (5+n))
    (pairs_nodup 2 (by decide) (by decide) _)
  let read (a : Nat × Nat) :=
    if 27*t ≤ a.1 then t*(a.1/3-9*t)+(a.2/2-8*t)
    else t*(a.2/2-9*t)+(a.1/3-8*t)
  have hc : Codes (fun a => a < t*t) (L (5+n)) := by
    refine coded_image code read ?_
    intro z hz
    let x := 9*t + z/t
    let y := 8*t + z%t
    have xi : z/t < t := (Nat.div_lt_iff_lt_mul ht).mpr hz
    have yj := Nat.mod_lt z ht
    have xi0 := Nat.zero_le (z/t)
    have yj0 := Nat.zero_le (z%t)
    have h1 : (3*x,2*y) ∈ pairs 2 0 1 (5+n) := by
      apply (mem_pairs (by omega) (by decide) (by decide) (by decide)).mpr
      exact ⟨full (by change 16*t ≤ 3*x; omega) (by change 3*x < 32*t; omega),
        full (by change 16*t ≤ 2*y; omega) (by change 2*y < 32*t; omega),by omega⟩
    have h2 : (3*y,2*x) ∈ pairs 2 0 1 (5+n) := by
      apply (mem_pairs (by omega) (by decide) (by decide) (by decide)).mpr
      exact ⟨full (by change 16*t ≤ 3*y; omega) (by change 3*y < 32*t; omega),
        full (by change 16*t ≤ 2*x; omega) (by change 2*x < 32*t; omega),by omega⟩
    rcases ep _ h1 _ h2 (by intro eq; have : 3*x=3*y := congrArg Prod.fst eq; omega)
      (by change 3*x*(2*y)=3*y*(2*x); ac_rfl) with h|h
    · refine ⟨_,h,?_⟩
      simp only [read,if_pos (show 27*t ≤ 3*x by omega),
        Nat.mul_div_cancel_left _ (by decide : 0 < 3),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2),x,y,Nat.add_sub_cancel_left,Nat.div_add_mod]
    · refine ⟨_,h,?_⟩
      simp only [read,if_neg (show ¬27*t ≤ 3*y by omega),
        Nat.mul_div_cancel_left _ (by decide : 0 < 3),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2),x,y,Nat.add_sub_cancel_left,Nat.div_add_mod]
  rw [show 4^n=t*t from Nat.mul_pow 2 2 n]
  simpa only [List.length_range] using
    length_le_codes hc (List.nodup_range (n:=t*t)) (fun _ h => List.mem_range.mp h)

theorem table (n : Nat) : (pairs 2 0 1 (5+n)).length ≤ 136*4^n := by
  rw [pairs_length (by omega) (by decide) (by decide) (by decide)]
  rw [wordCount,if_pos rfl,show 5+n-1=4+n by omega,Nat.pow_add,
    show 4^n=2^n*2^n from Nat.mul_pow 2 2 n]
  have h : 0 < 2^n := Nat.pow_pos (by decide)
  have hh := Nat.mul_le_mul_left (16*2^n) (show 16*2^n+1 ≤ 17*2^n by omega)
  rw [Nat.mul_mul_mul_comm 16 _ 17] at hh
  change (16*2^n)*(16*2^n+1)/2 ≤ _
  omega

theorem positive_fraction (n : Nat) :
    (pairs 2 0 1 (5+n)).length ≤ 136*M (5+n) :=
  Nat.le_trans (table n) (Nat.mul_le_mul_left _ (Nat.le_trans (loss_lower n)
    (Comparison.partition _ (pairs_nodup 2 (by decide) (by decide) (5+n))).1))

def ExactFour (f : Nat → Nat) := RootLower f 4 1 ∧ RootUpper f 4 1

theorem rate : ExactFour (collisionCount 2 0 1) ∧ ExactFour L ∧ ExactFour M := by
  have lo : RootLower L 4 1 := by
    apply rootLower_of_tail L (C:=1) (r:=5) (by decide)
    intro k
    simpa using loss_lower k
  have hi : RootUpper L 4 1 := by
    apply rootUpper_of_tail L (C:=136) (r:=5) (by decide)
    intro k
    simp only [Nat.one_pow,Nat.mul_one]
    exact Nat.le_trans (Nat.sub_le _ _) (table k)
  obtain ⟨h,_,g⟩ := same_rates (by decide : 2 ≤ 2) (by decide : 0 < 1) (by decide : 1 < 2)
  exact ⟨⟨h.symm.lower (by decide) lo,h.symm.upper (by decide) hi⟩,⟨lo,hi⟩,
    g.lower (by decide) lo,g.upper (by decide) hi⟩

end DP.Gen.Binary
