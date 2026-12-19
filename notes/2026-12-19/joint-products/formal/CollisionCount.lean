
import Loss

/-!
The actual collision count, by direct enumeration.

The list enumerates unordered pairs of different representations with the
same product. The order of the larger factors orients the two pairs once.
No factorization or small-ratio lemma enters the enumeration.
-/

namespace DP

private def groupRow (l : List (Nat × Nat)) (a : Nat × Nat) :=
  (l.filter (fun b => decide (b.1 < a.1 ∧ repProduct a = repProduct b))).map
    (fun b => (a.1, b.1, b.2, a.2))

def collisions (k : Nat) : List (Nat × Nat × Nat × Nat) :=
  (pairs k).flatMap (groupRow (pairs k))

def collisionCount (k : Nat) : Nat := (collisions k).length

theorem mem_collisions {k : Nat} {r : Nat × Nat × Nat × Nat}
    (hk : 0 < k) : r ∈ collisions k ↔ Collision k r := by
  constructor
  · intro hm
    obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp hm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hb,h⟩ := List.mem_filter.mp hb
    obtain ⟨hl,he⟩ := of_decide_eq_true h
    obtain ⟨h1,h4,_⟩ := mem_pairs.mp ha
    obtain ⟨h2,h3,h32⟩ := mem_pairs.mp hb
    have h43 := collision_order (pos_of_word hk h4) hl he
    exact ⟨h1,h2,h3,h4,h43,h32,hl,he⟩
  · rintro ⟨h1,h2,h3,h4,h43,h32,h21,he⟩
    refine List.mem_flatMap.mpr ⟨(r.1,r.2.2.2),mem_pairs.mpr ⟨h1,h4,by omega⟩,?_⟩
    refine List.mem_map.mpr ⟨(r.2.1,r.2.2.1),List.mem_filter.mpr
      ⟨mem_pairs.mpr ⟨h2,h3,h32⟩,?_⟩,rfl⟩
    exact decide_eq_true ⟨h21,he⟩

theorem collisions_nodup (k : Nat) : (collisions k).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ ((pairs_nodup k).sublist List.filter_sublist)
    intro x y h e
    exact h (Prod.ext (congrArg (fun r => r.2.1) e) (congrArg (fun r => r.2.2.1) e))
  · apply List.Pairwise.imp _ (pairs_nodup k)
    intro a b h x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    intro e
    exact h (Prod.ext (congrArg (fun r => r.1) e) (congrArg (fun r => r.2.2.2) e))

theorem count_le_codes {k B : Nat} (hk : 0 < k) (hc : Codes (Collision k) B) :
    collisionCount k ≤ B :=
  length_le_codes hc (collisions_nodup k) (fun _ h => (mem_collisions hk).mp h)

theorem codes_count {k : Nat} (hk : 0 < k) : Codes (Collision k) (collisionCount k) := by
  let g (i : Nat) := (collisions k)[i]?.getD (0,0,0,0)
  refine coded_image (interval_codes (collisionCount k)) g ?_
  intro r hr
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((mem_collisions hk).mpr hr)
  refine ⟨i,hi,?_⟩
  simp [g, List.getElem?_eq_getElem hi, he]

theorem loss_le_count {k : Nat} (hk : 0 < k) :
    loss (pairs k) ≤ collisionCount k :=
  pairs_loss_le hk (codes_count hk)

theorem ambiguous_le_count {k : Nat} (hk : 0 < k) :
    ambiguous (pairs k) ≤ 2 * collisionCount k :=
  pairs_ambiguous_le hk (codes_count hk)

end DP

