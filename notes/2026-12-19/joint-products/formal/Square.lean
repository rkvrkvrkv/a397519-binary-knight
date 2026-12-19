import CollisionCount
import NoSquare

/-! Every nontrivial product collision uses four distinct words. -/
namespace DP

def squareCount (k : Nat) : Nat :=
  ((collisions k).filter (fun r => decide (r.2.1 = r.2.2.1))).length

def fourCount (k : Nat) : Nat :=
  ((collisions k).filter (fun r => decide (r.2.1 ≠ r.2.2.1))).length

theorem count_split (k : Nat) : squareCount k + fourCount k = collisionCount k := by
  unfold squareCount fourCount collisionCount
  generalize collisions k = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases h : r.2.1 = r.2.2.1 <;> simp [h] at ih ⊢ <;> omega

theorem collision_strict {k : Nat} {r : Nat × Nat × Nat × Nat} (hk : 0 < k)
    (h : Collision k r) : r.2.2.1 < r.2.1 := by
  rcases r with ⟨x,u,v,w⟩
  change Word k x ∧ Word k u ∧ Word k v ∧ Word k w ∧
    w < v ∧ v ≤ u ∧ u < x ∧ x*w=u*v at h
  obtain ⟨hx,hu,hv,hw,h1,h2,h3,h4⟩ := h
  change v < u
  by_cases e : v=u
  · subst v
    exact (Digital.word_no_square hk hx hu hw h3 h1 h4).elim
  · omega

theorem squareCount_zero {k : Nat} (hk : 0 < k) : squareCount k = 0 := by
  let L := (collisions k).filter (fun r => decide (r.2.1 = r.2.2.1))
  have hem : L = [] := by
    have f (r) (hr : r ∈ L) : False := by
      obtain ⟨hm,he⟩ := List.mem_filter.mp hr
      have h := collision_strict hk ((mem_collisions hk).mp hm)
      exact Nat.ne_of_lt h (of_decide_eq_true he).symm
    cases t : L with
    | nil => rfl
    | cons a t' => exact (f a (by rw [t]; simp)).elim
  change L.length = 0
  rw [hem]
  rfl

theorem fourCount_eq {k : Nat} (hk : 0 < k) : fourCount k = collisionCount k := by
  have h := count_split k
  rw [squareCount_zero hk,Nat.zero_add] at h
  exact h

end DP
