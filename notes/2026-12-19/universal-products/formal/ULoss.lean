import UPairs
import Ratio
import Encode

/-!
From a code for collisions to a bound on the actual multiplication table.

Pairs are sorted larger entry first and include squares. Within each product
class, retain the representation with least first entry. Each remaining pair
occurs as the outer pair of a collision. Every ambiguous pair is one of the
two pairs of some collision, giving a factor of two for that count.
-/

namespace DP.Gen

def repProduct (a : Nat × Nat) : Nat := a.1 * a.2

def distinctProducts (l : List (Nat × Nat)) : List Nat :=
  (l.map repProduct).eraseDups

def loss (l : List (Nat × Nat)) : Nat :=
  l.length - (distinctProducts l).length

def hasAlternative (l : List (Nat × Nat)) (a : Nat × Nat) : Bool :=
  l.any (fun b => decide (a ≠ b ∧ repProduct a = repProduct b))

def ambiguous (l : List (Nat × Nat)) : Nat :=
  (l.filter (hasAlternative l)).length

theorem hasAlternative_iff {l : List (Nat × Nat)} {a : Nat × Nat} :
    hasAlternative l a = true ↔ ∃ b ∈ l, a ≠ b ∧ repProduct a = repProduct b := by
  simp only [hasAlternative, List.any_eq_true, decide_eq_true_eq]

private theorem dedup_spec (l r : List Nat) (hr : r.Nodup) :
    (List.eraseDups.loop l r).Nodup ∧
    ∀ z, z ∈ List.eraseDups.loop l r ↔ z ∈ l ∨ z ∈ r := by
  induction l generalizing r with
  | nil =>
    rw [List.eraseDups.loop]
    exact ⟨(List.reverse_perm r).symm.nodup hr, by simp⟩
  | cons a t ih =>
    rw [List.eraseDups.loop]
    cases he : List.elem a r with
    | false =>
      have hn : a ∉ r := fun h => by
        exact Bool.noConfusion (he.symm.trans (List.elem_iff.mpr h))
      obtain ⟨hd,hm⟩ := ih (a::r) (List.nodup_cons.mpr ⟨hn,hr⟩)
      refine ⟨hd, fun z => ?_⟩
      change z ∈ List.eraseDups.loop t (a::r) ↔ _
      rw [hm, List.mem_cons, List.mem_cons]
      exact ⟨fun h => h.elim (fun h => .inl (.inr h))
        (fun h => h.elim (fun e => .inl (.inl e)) .inr),
        fun h => h.elim (fun h => h.elim (fun e => .inr (.inl e)) .inl)
          (fun h => .inr (.inr h))⟩
    | true =>
      have ha := List.elem_iff.mp he
      obtain ⟨hd,hm⟩ := ih r hr
      refine ⟨hd, fun z => ?_⟩
      change z ∈ List.eraseDups.loop t r ↔ _
      rw [hm, List.mem_cons]
      constructor
      · exact fun h => h.elim (fun h => .inl (.inr h)) .inr
      · rintro ((rfl | h) | h)
        · exact .inr ha
        · exact .inl h
        · exact .inr h

theorem distinctProducts_nodup (l : List (Nat × Nat)) : (distinctProducts l).Nodup :=
  (dedup_spec (l.map repProduct) [] (by simp)).1

theorem mem_distinctProducts {l : List (Nat × Nat)} {z : Nat} :
    z ∈ distinctProducts l ↔ ∃ a ∈ l, repProduct a = z := by
  simpa only [List.mem_map, List.not_mem_nil, or_false] using
    (dedup_spec (l.map repProduct) [] (by simp)).2 z

private def lower (l : List (Nat × Nat)) (a : Nat × Nat) : Bool :=
  l.any (fun b => decide (b.1 < a.1 ∧ repProduct b = repProduct a))

private theorem lower_iff {l : List (Nat × Nat)} {a : Nat × Nat} :
    lower l a = true ↔ ∃ b ∈ l, b.1 < a.1 ∧ repProduct b = repProduct a := by
  simp only [lower, List.any_eq_true, decide_eq_true_eq]

private theorem filter_split {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true,
      if_true, Bool.false_eq_true, if_false, List.length_cons] <;> omega

private theorem eq_pair {a b : Nat × Nat} (ha : 0 < a.1)
    (hx : a.1 = b.1) (he : repProduct a = repProduct b) : a = b := by
  unfold repProduct at he
  rw [← hx] at he
  exact Prod.ext hx (Nat.mul_left_cancel ha he)


theorem positive_input {base d e k x : Nat} (hb : 2 ≤ base) (h : Allowed base d e k x) :
    0 < x := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) h.1

private theorem canonical {base d e k : Nat} (hp : 2 ≤ base) {a b : Nat × Nat}
    (ha : Allowed base d e k a.1 ∧ Allowed base d e k a.2 ∧ a.2 ≤ a.1)
    (hb : Allowed base d e k b.1 ∧ Allowed base d e k b.2 ∧ b.2 ≤ b.1)
    (hlt : b.1 < a.1) (he : repProduct a = repProduct b) :
    Collision base d e k (a.1,b.1,b.2,a.2) := by
  have hw := collision_order (positive_input hp ha.2.1) hlt he
  exact ⟨ha.1,hb.1,hb.2.1,ha.2.1,hw,hb.2.2,hlt,he⟩


/-- Number of discarded representations after one is kept per product. -/
theorem loss_le {base d e k B : Nat} (hp : 2 ≤ base) (hc : Codes (Collision base d e k) B)
    (l : List (Nat × Nat)) (hd : l.Nodup)
    (hs : ∀ a ∈ l, Allowed base d e k a.1 ∧ Allowed base d e k a.2 ∧ a.2 ≤ a.1) :
    loss l ≤ B := by
  let keep := l.filter (fun a => !(lower l a))
  let discard := l.filter (lower l)
  have hkeep : (keep.map repProduct).Nodup := by
    apply List.pairwise_map.mpr
    have nd : keep.Nodup := hd.sublist List.filter_sublist
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb hne he
    obtain ⟨ha',na⟩ := List.mem_filter.mp ha
    obtain ⟨hb',nb⟩ := List.mem_filter.mp hb
    have ea : lower l a ≠ true := by simpa only [Bool.not_eq_true', Bool.not_eq_true] using na
    have eb : lower l b ≠ true := by simpa only [Bool.not_eq_true', Bool.not_eq_true] using nb
    rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
    · exact eb (lower_iff.mpr ⟨a,ha',h,he⟩)
    · exact hne (eq_pair (positive_input hp (hs a ha').1) h he)
    · exact ea (lower_iff.mpr ⟨b,hb',h,Eq.symm he⟩)
  have sub : keep.map repProduct ⊆ distinctProducts l := by
    intro z hz
    obtain ⟨a,ha,hz⟩ := List.mem_map.mp hz
    exact mem_distinctProducts.mpr ⟨a,(List.mem_filter.mp ha).1,hz⟩
  have kept := nodup_length_le_subset hkeep sub
  rw [List.length_map] at kept
  have cc : Codes (fun a => a ∈ discard) B := by
    refine coded_image hc (fun r => (r.1, r.2.2.2)) ?_
    intro a ha
    obtain ⟨ha',hl⟩ := List.mem_filter.mp ha
    obtain ⟨b,hb,hlt,he⟩ := lower_iff.mp hl
    exact ⟨_, canonical hp (hs a ha') (hs b hb) hlt he.symm, rfl⟩
  have left : discard.length ≤ B :=
    length_le_codes cc (hd.sublist List.filter_sublist) (fun _ hx => hx)
  have split : discard.length + keep.length = l.length := filter_split (lower l) l
  unfold loss
  omega

/-- A collision has precisely two candidate endpoint pairs. -/
private def endpoint (i : Nat) (r : Nat × Nat × Nat × Nat) : Nat × Nat :=
  if i = 0 then (r.1,r.2.2.2) else (r.2.1,r.2.2.1)

/-- Count all pairs admitting another representation, including one
representative of each nontrivial product class. -/
theorem ambiguous_le {base d e k B : Nat} (hp : 2 ≤ base) (hc : Codes (Collision base d e k) B)
    (l : List (Nat × Nat)) (hd : l.Nodup)
    (hs : ∀ a ∈ l, Allowed base d e k a.1 ∧ Allowed base d e k a.2 ∧ a.2 ≤ a.1) :
    ambiguous l ≤ 2*B := by
  let bad := l.filter (hasAlternative l)
  let F (i : Nat) (a : Nat × Nat) := ∃ r, Collision base d e k r ∧ endpoint i r = a
  have bound : Codes (fun a => a ∈ bad) (2*B) := by
    refine codes_union (F:=F) (interval_codes 2)
      (fun i _ => coded_image hc (endpoint i) (fun _ h => h)) ?_
    intro a ha
    obtain ⟨ha',h⟩ := List.mem_filter.mp ha
    obtain ⟨b,hb,hne,he⟩ := hasAlternative_iff.mp h
    rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
    · exact ⟨1,by decide,_,canonical hp (hs b hb) (hs a ha') h he.symm,rfl⟩
    · exact (hne (eq_pair (positive_input hp (hs a ha').1) h he)).elim
    · exact ⟨0,by decide,_,canonical hp (hs a ha') (hs b hb) h he,rfl⟩
  exact length_le_codes bound (hd.sublist List.filter_sublist) (fun _ hx => hx)


theorem pairs_loss_le {b d e k B : Nat} (hk : 0 < k) (hb : 2 ≤ b) (hd : d < e) (he : e < b)
    (hc : Codes (Collision b d e k) B) :
    loss (pairs b d e k) ≤ B :=
  loss_le hb hc _ (pairs_nodup b hd he k) (fun _ h => (mem_pairs hk hb hd he).mp h)

theorem pairs_ambiguous_le {b d e k B : Nat} (hk : 0 < k) (hb : 2 ≤ b) (hd : d < e) (he : e < b)
    (hc : Codes (Collision b d e k) B) :
    ambiguous (pairs b d e k) ≤ 2*B :=
  ambiguous_le hb hc _ (pairs_nodup b hd he k) (fun _ h => (mem_pairs hk hb hd he).mp h)

end DP.Gen
