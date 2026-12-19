import UBase

/-!
Direct enumeration of positive words with exactly k digits. A leading
zero is excluded. Each unordered pair occurs once, larger entry first.
-/

namespace DP.Gen

/-- At the first (most significant) position use only nonzero digits. -/
def words (b d e : Nat) : Nat → List Nat
  | 0 => []
  | 1 => if d=0 then [e] else [d,e]
  | k+2 =>
    (words b d e (k+1)).map (fun x => b*x+d) ++
    (words b d e (k+1)).map (fun x => b*x+e)

/-- Closed formula for positive lengths. -/
def wordCount (d k : Nat) := if d=0 then 2^(k-1) else 2^k

variable {b d e k x : Nat}

theorem words_length (b d e : Nat) {k : Nat} (hk : 0 < k) :
    (words b d e k).length = wordCount d k := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => by_cases h : d=0 <;> simp [words,wordCount,h]
    | succ k ih =>
      rw [words, List.length_append, List.length_map, List.length_map, ih (by omega)]
      by_cases h : d=0
      · simp only [wordCount,h,if_true,Nat.add_sub_cancel]
        rw [Nat.pow_succ]; omega
      · simp only [wordCount,h,if_false]
        rw [Nat.pow_succ 2 (k+1)]; omega

theorem words_nodup (b : Nat) {d e : Nat} (hd : d < e) (he : e < b) (k : Nat) :
    (words b d e k).Nodup := by
  have hb : 0 < b := by omega
  cases k with
  | zero => simp [words]
  | succ k =>
    induction k with
    | zero => by_cases h : d=0 <;> simp [words, h, Nat.ne_of_lt hd]
    | succ k ih =>
      rw [words, List.Nodup, List.pairwise_append]
      refine ⟨List.Pairwise.map _ ?_ ih, List.Pairwise.map _ ?_ ih, ?_⟩
      · intro x y hxy h
        exact hxy (Nat.mul_left_cancel hb (Nat.add_right_cancel h))
      · intro x y hxy h
        exact hxy (Nat.mul_left_cancel hb (Nat.add_right_cancel h))
      · intro u hu v hv
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
        intro heq
        have hmod := congrArg (· % b) heq
        dsimp only at hmod
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : d < b),
          Nat.mod_eq_of_lt he] at hmod
        omega

theorem allowed_step (hk : 0 < k) (hb : 0 < b) :
    Allowed b d e (k+1) x ↔ Allowed b d e k (x/b) ∧ (x%b = d ∨ x%b = e) := by
  have hl : b^(k-1) * b = b^k := by
    rw [← Nat.pow_succ, show (k-1).succ = k by omega]
  constructor
  · intro hx
    refine ⟨⟨(Nat.le_div_iff_mul_le hb).mpr ?_, (Nat.div_lt_iff_lt_mul hb).mpr ?_, ?_⟩, ?_⟩
    · rw [hl]; exact hx.1
    · rw [← Nat.pow_succ]; exact hx.2.1
    · intro i hi
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
      exact hx.2.2 (i+1) (by omega)
    · simpa using hx.2.2 0 (by omega)
  · rintro ⟨⟨h0,h1,h2⟩,h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_sub_cancel, ← hl]
      exact (Nat.le_div_iff_mul_le hb).mp h0
    · rw [Nat.pow_succ]
      exact (Nat.div_lt_iff_lt_mul hb).mp h1
    · intro i hi
      cases i with
      | zero => simpa
      | succ i =>
        have hh := h2 i (by omega)
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ] at hh
        exact hh

theorem mem_words (hk : 0 < k) (hb : 2 ≤ b) (hd : d < e) (he : e < b) :
    x ∈ words b d e k ↔ Allowed b d e k x := by
  have hp : 0 < b := by omega
  cases k with
  | zero => omega
  | succ k =>
    induction k generalizing x with
    | zero =>
      rw [words]
      constructor
      · intro h
        have hx : 0 < x ∧ x < b ∧ (x = d ∨ x = e) := by
          by_cases h0 : d=0 <;> simp [h0] at h <;> omega
        refine ⟨by simpa using hx.1, by simpa using hx.2.1, ?_⟩
        intro i hi
        rw [show i=0 by omega, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx.2.1]
        exact hx.2.2
      · intro h
        have hx : x < b := by simpa using h.2.1
        have hx' : 1 ≤ x := by simpa using h.1
        have h0 := h.2.2 0 (by decide)
        rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx] at h0
        by_cases h1 : d=0 <;> simp [h1] <;> omega
    | succ k ih =>
      rw [words, List.mem_append, List.mem_map, List.mem_map, allowed_step (by omega) hp]
      constructor
      · rintro (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩)
        · rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : d < b), Nat.add_zero,
             Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : d < b)]
          exact ⟨(ih (by omega)).mp ha, Or.inl rfl⟩
        · rw [Nat.mul_add_div hp, Nat.div_eq_of_lt he, Nat.add_zero,
              Nat.mul_add_mod, Nat.mod_eq_of_lt he]
          exact ⟨(ih (by omega)).mp ha, Or.inr rfl⟩
      · rintro ⟨hw,hl⟩
        rcases hl with hh | hh
        · exact Or.inl ⟨x/b, (ih (by omega)).mpr hw, by rw [← hh, Nat.div_add_mod]⟩
        · exact Or.inr ⟨x/b, (ih (by omega)).mpr hw, by rw [← hh, Nat.div_add_mod]⟩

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

def pairs (b d e k : Nat) := PairList.table (words b d e k)

theorem mem_pairs {y : Nat} (hk : 0 < k) (hb : 2 ≤ b) (hd : d < e) (he : e < b) :
    (x,y) ∈ pairs b d e k ↔ Allowed b d e k x ∧ Allowed b d e k y ∧ y ≤ x := by
  rw [pairs, PairList.mem_table, mem_words hk hb hd he, mem_words hk hb hd he]

theorem pairs_nodup (b : Nat) {d e : Nat} (hd : d < e) (he : e < b) (k : Nat) :
    (pairs b d e k).Nodup :=
  PairList.table_nodup (words_nodup b hd he k)

theorem pairs_length (hk : 0 < k) (_hb : 2 ≤ b) (_hd : d < e) (_he : e < b) :
    (pairs b d e k).length = wordCount d k * (wordCount d k + 1) / 2 := by
  have hh := PairList.table_size (words b d e k)
  rw [words_length b d e hk] at hh
  rw [pairs, ← hh, Nat.mul_div_right _ (by decide)]

theorem four_le_eight_table (hk : 0 < k) (hb : 2 ≤ b) (hd : d < e) (he : e < b) :
    4^k ≤ 8*(pairs b d e k).length := by
  have h : 2^k ≤ 2 * wordCount d k := by
    by_cases h0 : d=0
    · rw [wordCount, if_pos h0, ← Nat.pow_succ', show (k-1).succ = k by omega]
      exact Nat.le_refl _
    · rw [wordCount, if_neg h0]; omega
  have h2 := Nat.mul_le_mul h h
  rw [← Nat.mul_pow, Nat.mul_mul_mul_comm, show (2:Nat) * 2 = 4 by decide] at h2
  rw [pairs_length hk hb hd he, Nat.mul_add, Nat.mul_one]
  have hw : 1 ≤ wordCount d k := by
    unfold wordCount
    split <;> exact Nat.pow_pos (by decide)
  omega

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

end DP.Gen
