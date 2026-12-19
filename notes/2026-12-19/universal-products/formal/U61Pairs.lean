import URatioPairs
import U61Graph

namespace DP.Gen.Rate

open RatioPairs

/-- An arbitrary duplicate-free list of solutions to 49*x=61*y. -/
theorem pairs_le_count {k : Nat} (hk : 0 < k) {xs : List (Nat × Nat)}
    (hn : xs.Nodup) (h : ∀ z ∈ xs, Word k z.1 ∧ Word k z.2 ∧ 49*z.1 = 61*z.2) :
    xs.length * (xs.length-1) / 2 ≤ collisionCount 4 2 3 k := by
  apply le_count (q:=49) (p:=61) hk (by decide) (by decide) (by decide)
    (by decide) (by decide) hn
  intro z hz
  obtain ⟨hx,hy,eq⟩ := h z hz
  exact ⟨valid hk hx,valid hk hy,eq⟩

/-- Number of collisions in base four with the ratio 61/49. -/
def ratioCollisions (k : Nat) : Nat := (slice 4 2 3 61 49 k).length

theorem ratioCollisions_eq (k : Nat) :
    ratioCollisions k = ratioCount k * (ratioCount k - 1) / 2 := by
  by_cases hk : k=0
  · subst k
    rfl
  have hp : 0 < k := by omega
  apply eq_slice hp (by decide) (by decide) (by decide)
    (by decide) (by decide) (ratioPairs_nodup k)
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy,eq⟩ := mem_ratioPairs.mp hz
    exact ⟨valid hp hx,valid hp hy,eq⟩
  · rintro ⟨x,y⟩ ⟨hx,hy,eq⟩
    change 49*x=61*y at eq
    rw [ratioPairs, if_neg hk, List.mem_filter, mem_pairs hp
      (by decide) (by decide) (by decide)]
    exact ⟨⟨hx,hy,by omega⟩,decide_eq_true eq⟩

theorem ratioCollisions_paths (k : Nat) :
    ratioCollisions k = paths k .s0 * (paths k .s0 - 1) / 2 := by
  rw [ratioCollisions_eq,ratioCount_eq]

theorem ratioCount_le_collisions (k : Nat) :
    ratioCount k * (ratioCount k - 1) / 2 ≤ collisionCount 4 2 3 k := by
  rw [← ratioCollisions_eq]
  exact slice_le 4 2 3 61 49 k

end DP.Gen.Rate
