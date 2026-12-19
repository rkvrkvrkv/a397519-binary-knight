import Base

/-!
A concrete, duplicate-free enumeration of the base-four words and of
unordered pairs of them, including squares. The pair convention is
larger entry first. Neither square roots nor division on reals are used.
-/

namespace DP

/-- Add one new least significant digit at each step. -/
def words : Nat → List Nat
  | 0 => [0]
  | k+1 => (words k).map (fun x => 4*x+2) ++ (words k).map (fun x => 4*x+3)

theorem words_length (k : Nat) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [words, List.length_append, List.length_map, List.length_map,
      ih, Nat.pow_succ]; omega

theorem words_nodup (k : Nat) : (words k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, List.Nodup, List.pairwise_append]
    refine ⟨List.Pairwise.map _ ?_ ih, List.Pairwise.map _ ?_ ih, ?_⟩
    · intro a b hab; dsimp; omega
    · intro a b hab; dsimp; omega
    · intro x hx y hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      dsimp
      omega

theorem word_succ {k x : Nat} :
    Word (k+1) x ↔ Word k (x/4) ∧ 2 ≤ x%4 := by
  constructor
  · intro hx
    refine ⟨⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr ?_, ?_⟩, ?_⟩
    · rw [← Nat.pow_succ]; exact hx.1
    · intro i hi
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
      exact hx.2 (i+1) (by omega)
    · simpa using hx.2 0 (by omega)
  · rintro ⟨⟨h0,h1⟩,h2⟩
    refine ⟨?_, ?_⟩
    · rw [Nat.pow_succ]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp h0
    · intro i hi
      cases i with
      | zero => simpa
      | succ i =>
        have e := h1 i (by omega)
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ] at e
        exact e

theorem mem_words {k x : Nat} : x ∈ words k ↔ Word k x := by
  induction k generalizing x with
  | zero =>
    simp [words, Word]
  | succ k ih =>
    rw [words, List.mem_append, List.mem_map, List.mem_map, word_succ]
    constructor
    · rintro (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩)
      · exact ⟨ih.mp (by rwa [show (4*a+2)/4=a by omega]), by omega⟩
      · exact ⟨ih.mp (by rwa [show (4*a+3)/4=a by omega]), by omega⟩
    · rintro ⟨hw,hl⟩
      rcases (show x%4=2 ∨ x%4=3 by omega) with hh | hh
      · exact Or.inl ⟨x/4, ih.mpr hw, by omega⟩
      · exact Or.inr ⟨x/4, ih.mpr hw, by omega⟩

namespace PairList

def sorted (x y : Nat) : Nat × Nat := (max x y, min x y)

def table : List Nat → List (Nat × Nat)
  | [] => []
  | x::xs => (x::xs).map (sorted x) ++ table xs

theorem table_size (xs : List Nat) :
    2 * (table xs).length = xs.length * (xs.length + 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [table, List.length_append, List.length_map, List.length_cons]
    rw [Nat.add_mul xs.length, Nat.mul_add xs.length (xs.length+1), Nat.mul_one, Nat.one_mul]
    omega

theorem mem_table {x y : Nat} {xs : List Nat} :
    (x,y) ∈ table xs ↔ x ∈ xs ∧ y ∈ xs ∧ y ≤ x := by
  induction xs with
  | nil => simp [table]
  | cons a xs ih =>
    rw [table, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨b,hb,e⟩ | ⟨hx,hy,hxy⟩)
      · simp only [sorted, Prod.mk.injEq] at e
        rcases Nat.le_total a b with h | h
        · rw [show x = b by omega, show y = a by omega]
          exact ⟨hb, List.mem_cons.mpr (Or.inl rfl), h⟩
        · rw [show x = a by omega, show y = b by omega]
          exact ⟨List.mem_cons.mpr (Or.inl rfl), hb, h⟩
      · exact ⟨List.mem_cons.mpr (Or.inr hx), List.mem_cons.mpr (Or.inr hy), hxy⟩
    · rintro ⟨hx,hy,hxy⟩
      rcases List.mem_cons.mp hx with e | hx'
      · exact Or.inl ⟨y,hy, by simp only [sorted, Prod.mk.injEq]; omega⟩
      rcases List.mem_cons.mp hy with e | hy'
      · exact Or.inl ⟨x,hx, by simp only [sorted, Prod.mk.injEq]; omega⟩
      exact Or.inr ⟨hx',hy',hxy⟩

theorem table_nodup {xs : List Nat} (h : xs.Nodup) : (table xs).Nodup := by
  induction xs with
  | nil => simp [table]
  | cons x xs ih =>
    rw [table, List.Nodup, List.pairwise_append]
    have he := List.nodup_cons.mp h
    refine ⟨List.Pairwise.map _ ?_ h, ih he.2, ?_⟩
    · intro a b hab heq
      simp only [sorted, Prod.mk.injEq] at heq
      omega
    · intro p hp z hz heq
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hp
      rw [← heq, ← hb] at hz
      have hh := mem_table.mp hz
      rcases Nat.le_total x b with h | h
      · exact he.1 (by simpa only [Nat.min_eq_left h] using hh.2.1)
      · exact he.1 (by simpa only [Nat.max_eq_left h] using hh.1)

end PairList

def pairs (k : Nat) := PairList.table (words k)

theorem mem_pairs {k x y : Nat} :
    (x,y) ∈ pairs k ↔ Word k x ∧ Word k y ∧ y ≤ x := by
  rw [pairs, PairList.mem_table, mem_words, mem_words]

theorem pairs_nodup (k : Nat) : (pairs k).Nodup :=
  PairList.table_nodup (words_nodup k)

theorem pairs_length (k : Nat) : (pairs k).length = 2^k * (2^k+1) / 2 := by
  have he := PairList.table_size (words k)
  rw [words_length] at he
  rw [pairs, ← he, Nat.mul_div_right _ (by decide)]

theorem nodup_length_le_subset {xs ys : List Nat} (h : xs.Nodup)
    (hs : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have h' := List.nodup_cons.mp h
    have hm : x ∈ ys := hs (List.mem_cons.mpr (Or.inl rfl))
    have ht : xs ⊆ ys.erase x := by
      intro a ha
      have hne : a ≠ x := by
        intro he
        exact h'.1 (he ▸ ha)
      exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons.mpr (Or.inr ha)))
    have hh := ih h'.2 ht
    rw [List.length_erase_of_mem hm] at hh
    have hpos : 0 < ys.length := by
      cases ys with
      | nil => simp at hm
      | cons => simp
    rw [List.length_cons]
    omega

/-- On any concrete duplicate-free list satisfying S, an injection
bounded by n proves the actual list length is at most n. -/
theorem length_le_codes {α : Type} {S : α → Prop} {n : Nat} {xs : List α}
    (hc : Codes S n) (hnd : xs.Nodup) (hs : ∀ x, x ∈ xs → S x) :
    xs.length ≤ n := by
  obtain ⟨f,hb,hinj⟩ := hc
  have hn : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hnd
    intro x y hx hy ne eq
    exact ne (hinj x y (hs x hx) (hs y hy) eq)
  have he : xs.map f ⊆ List.range n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (hb x (hs x hx))
  simpa only [List.length_range, List.length_map] using nodup_length_le_subset hn he

end DP
