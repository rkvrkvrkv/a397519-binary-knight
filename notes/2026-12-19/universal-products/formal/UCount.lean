
import ULoss

/-!
The actual collision count, by direct enumeration.

The list enumerates unordered pairs of different representations with the
same product. The order of the larger factors orients the two pairs once.
No factorization or small-ratio lemma enters the enumeration.
-/

namespace DP.Gen

private def groupRow (l : List (Nat × Nat)) (a : Nat × Nat) :=
  (l.filter (fun b => decide (b.1 < a.1 ∧ repProduct a = repProduct b))).map
    (fun b => (a.1, b.1, b.2, a.2))

def collisions (b d e k : Nat) : List (Nat × Nat × Nat × Nat) :=
  (pairs b d e k).flatMap (groupRow (pairs b d e k))

def collisionCount (b d e k : Nat) : Nat := (collisions b d e k).length

theorem mem_collisions {b d e k : Nat} {r : Nat × Nat × Nat × Nat}
    (hk : 0 < k) (hb : 2 ≤ b) (hd : d < e) (he : e < b) : r ∈ collisions b d e k ↔ Collision b d e k r := by
  constructor
  · intro hm
    obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hw,h⟩ := List.mem_filter.mp hw
    obtain ⟨hl,eq⟩ := of_decide_eq_true h
    obtain ⟨h1,h4,_⟩ := (mem_pairs hk hb hd he).mp ha
    obtain ⟨h2,h3,h32⟩ := (mem_pairs hk hb hd he).mp hw
    have h43 := collision_order (positive_input hb h4) hl eq
    exact ⟨h1,h2,h3,h4,h43,h32,hl,eq⟩
  · rintro ⟨h1,h2,h3,h4,h43,h32,h21,eq⟩
    refine List.mem_flatMap.mpr ⟨(r.1,r.2.2.2),(mem_pairs hk hb hd he).mpr ⟨h1,h4,by omega⟩,?_⟩
    refine List.mem_map.mpr ⟨(r.2.1,r.2.2.1),List.mem_filter.mpr
      ⟨(mem_pairs hk hb hd he).mpr ⟨h2,h3,h32⟩,?_⟩,rfl⟩
    exact decide_eq_true ⟨h21,eq⟩

theorem collisions_nodup (b : Nat) {d e : Nat} (hd : d < e) (he : e < b) (k : Nat) : (collisions b d e k).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ ((pairs_nodup b hd he k).sublist List.filter_sublist)
    intro x y h e
    exact h (Prod.ext (congrArg (fun r => r.2.1) e) (congrArg (fun r => r.2.2.1) e))
  · apply List.Pairwise.imp _ (pairs_nodup b hd he k)
    intro a b h x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    intro e
    exact h (Prod.ext (congrArg (fun r => r.1) e) (congrArg (fun r => r.2.2.2) e))

theorem count_le_codes {b d e k B : Nat} (hk : 0 < k) (hb : 2 ≤ b) (hd : d < e) (he : e < b) (hc : Codes (Collision b d e k) B) :
    collisionCount b d e k ≤ B :=
  length_le_codes hc (collisions_nodup b hd he k) (fun _ h => (mem_collisions hk hb hd he).mp h)

theorem codes_count {b d e k : Nat} (hk : 0 < k) (hb : 2 ≤ b) (hd : d < e) (he : e < b) : Codes (Collision b d e k) (collisionCount b d e k) := by
  let g (i : Nat) := (collisions b d e k)[i]?.getD (0,0,0,0)
  refine coded_image (interval_codes (collisionCount b d e k)) g ?_
  intro r hr
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((mem_collisions hk hb hd he).mpr hr)
  refine ⟨i,hi,?_⟩
  simp [g, List.getElem?_eq_getElem hi, he]

theorem loss_le_count {b d e k : Nat} (hk : 0 < k) (hb : 2 ≤ b) (hd : d < e) (he : e < b) :
    loss (pairs b d e k) ≤ collisionCount b d e k :=
  pairs_loss_le hk hb hd he (codes_count hk hb hd he)

theorem ambiguous_le_count {b d e k : Nat} (hk : 0 < k) (hb : 2 ≤ b) (hd : d < e) (he : e < b) :
    ambiguous (pairs b d e k) ≤ 2 * collisionCount b d e k :=
  pairs_ambiguous_le hk hb hd he (codes_count hk hb hd he)

end DP.Gen

