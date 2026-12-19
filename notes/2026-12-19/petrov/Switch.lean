import Std

/-!
Switching two auxiliary labels in the balls problem.

A list position identifies one original colour. Its two entries are the
owners of the two balls with the selected labels. Parallel arcs and loops
are allowed. A `Flip` keeps each position or reverses its endpoints.

The argument eliminates a loop or contracts two consecutive directed
arcs. Reversing the contracted arc lifts to reversing both original arcs.
A terminal list has no common tail and head, so under the unit-imbalance
hypothesis it is the graph of a bijection. The list is fixed before a
subset is selected. This is the quantifier order in §2 of Petrov-Swaps.
-/

namespace Petrov

abbrev Arcs (V : Type) := List (V × V)
variable {V : Type}

/-- Each original position is retained or reversed, in the same order. -/
inductive Flip : Arcs V → Arcs V → Prop
  | nil : Flip [] []
  | keep (e : V × V) {a b : Arcs V} : Flip a b → Flip (e::a) (e::b)
  | turn (e : V × V) {a b : Arcs V} : Flip a b → Flip (e::a) (e.swap::b)

variable {A B C : Arcs V}

theorem flip_reorder (h : A.Perm B) (hf : Flip A C) :
    ∃ D, Flip B D ∧ C.Perm D := by
  induction h generalizing C with
  | nil => cases hf; exact ⟨_, .nil, .nil⟩
  | cons e _ ih =>
    cases hf with
    | keep _ hh =>
      obtain ⟨D,hd,hp⟩ := ih hh
      exact ⟨_, .keep e hd, .cons e hp⟩
    | turn _ hh =>
      obtain ⟨D,hd,hp⟩ := ih hh
      exact ⟨_, .turn e hd, .cons e.swap hp⟩
  | swap x y l =>
    cases hf with
    | keep _ hh =>
      cases hh with
      | keep _ ht => exact ⟨_, .keep x (.keep y ht), .swap _ _ _⟩
      | turn _ ht => exact ⟨_, .turn x (.keep y ht), .swap _ _ _⟩
    | turn _ hh =>
      cases hh with
      | keep _ ht => exact ⟨_, .keep x (.turn y ht), .swap _ _ _⟩
      | turn _ ht => exact ⟨_, .turn x (.turn y ht), .swap _ _ _⟩
  | trans _ _ ih ih' =>
    obtain ⟨D,hd,hp⟩ := ih hf
    obtain ⟨E,he,hq⟩ := ih' hd
    exact ⟨E,he,hp.trans hq⟩

variable [DecidableEq V]

def tails (A : Arcs V) (x : V) : Nat := (A.map Prod.fst).count x
def heads (A : Arcs V) (x : V) : Nat := (A.map Prod.snd).count x

theorem tails_cons (e : V × V) (A : Arcs V) (x : V) :
    tails (e::A) x = tails A x + if e.1 = x then 1 else 0 := by
  simp [tails, List.count_cons]

theorem heads_cons (e : V × V) (A : Arcs V) (x : V) :
    heads (e::A) x = heads A x + if e.2 = x then 1 else 0 := by
  simp [heads, List.count_cons]

theorem tails_perm (h : A.Perm B) (x : V) : tails A x = tails B x :=
  (h.map Prod.fst).count_eq x

theorem heads_perm (h : A.Perm B) (x : V) : heads A x = heads B x :=
  (h.map Prod.snd).count_eq x

/-- After reversing the selected arcs R of a reduced list, both
incidences at every vertex of the full list change as if R was reversed. -/
def Changes (A B R : Arcs V) : Prop :=
  ∀ x, tails B x + tails R x = tails A x + heads R x ∧
       heads B x + heads R x = heads A x + tails R x

/-- The order matters: a single witness M works for all selections. -/
def Supports (A M : Arcs V) : Prop :=
  (∀ x, tails A x + heads M x = heads A x + tails M x) ∧
  ∀ pick : V × V → Bool, ∃ B, Flip A B ∧ Changes A B (M.filter pick)

theorem self_support (A : Arcs V) : Supports A A := by
  refine ⟨fun _ => Nat.add_comm _ _, ?_⟩
  intro pick
  induction A with
  | nil => exact ⟨_, .nil, fun _ => ⟨rfl,rfl⟩⟩
  | cons e A ih =>
    obtain ⟨B,hf,hs⟩ := ih
    rw [List.filter_cons]
    split
    · refine ⟨_, .turn e hf, fun x => ?_⟩
      have := hs x
      simp only [tails_cons,heads_cons,Prod.fst_swap,Prod.snd_swap]
      omega
    · refine ⟨_, .keep e hf, fun x => ?_⟩
      have := hs x
      simp only [tails_cons,heads_cons]
      omega

theorem restore_order (h : A.Perm B) (hs : Supports B C) : Supports A C := by
  refine ⟨fun x => ?_, fun pick => ?_⟩
  · rw [tails_perm h, heads_perm h]
    exact hs.1 x
  · obtain ⟨D,hf,hd⟩ := hs.2 pick
    obtain ⟨E,he,hp⟩ := flip_reorder h.symm hf
    refine ⟨E,he,fun x => ?_⟩
    rw [tails_perm h, heads_perm h, ← tails_perm hp, ← heads_perm hp]
    exact hd x

theorem restore_loop (v : V) (hs : Supports A C) : Supports ((v,v)::A) C := by
  refine ⟨fun x => ?_, fun pick => ?_⟩
  · have := hs.1 x
    simp only [tails_cons, heads_cons]
    omega
  · obtain ⟨D,hf,hd⟩ := hs.2 pick
    refine ⟨_, .keep _ hf, fun x => ?_⟩
    have := hd x
    simp only [tails_cons, heads_cons]
    omega

theorem expand (a v b : V) (hs : Supports ((a,b)::A) C) :
    Supports ((a,v)::(v,b)::A) C := by
  refine ⟨fun x => ?_, fun pick => ?_⟩
  · have h := hs.1 x
    simp only [tails_cons, heads_cons] at h ⊢
    omega
  · obtain ⟨D,hf,hd⟩ := hs.2 pick
    cases hf with
    | keep _ h =>
      refine ⟨_, .keep _ (.keep _ h), fun x => ?_⟩
      have e := hd x
      simp only [tails_cons,heads_cons] at e ⊢
      omega
    | turn _ h =>
      refine ⟨_, .turn _ (.turn _ h), fun x => ?_⟩
      have e := hd x
      simp only [tails_cons,heads_cons,Prod.fst_swap,Prod.snd_swap] at e ⊢
      omega

local instance (priority := high) pairBEq : BEq (V × V) := instBEqOfDecidableEq

/-- Contraction stops when no vertex occurs on both sides. -/
theorem compress (A : Arcs V) :
    ∃ M, Supports A M ∧ ∀ x, tails M x = 0 ∨ heads M x = 0 := by
  by_cases h : ∃ v, 0 < tails A v ∧ 0 < heads A v
  · obtain ⟨v,outgoing,incoming⟩ := h
    obtain ⟨⟨a,w⟩,haw,hw⟩ := List.mem_map.mp (List.count_pos_iff.mp incoming)
    obtain ⟨⟨u,b⟩,hub,hu⟩ := List.mem_map.mp (List.count_pos_iff.mp outgoing)
    change w = v at hw
    change u = v at hu
    subst w
    subst u
    by_cases loop : a = v
    · subst a
      have hp := List.perm_cons_erase haw
      have hh := hp.length_eq
      rw [List.length_cons] at hh
      have hlen : (A.erase (v,v)).length < A.length := by omega
      obtain ⟨M,hs,hm⟩ := compress (A.erase (v,v))
      exact ⟨M,restore_order hp (restore_loop v hs),hm⟩
    · have hne : (v,b) ≠ (a,v) := fun he => loop (congrArg Prod.fst he.symm)
      have hd := (List.mem_erase_of_ne hne).mpr hub
      have hp := (List.perm_cons_erase haw).trans
        (.cons (a,v) (List.perm_cons_erase hd))
      let R := (A.erase (a,v)).erase (v,b)
      have hl : A.length = R.length + 1 + 1 := hp.length_eq
      have hlen : ((a,b)::R).length < A.length := by rw [List.length_cons]; omega
      obtain ⟨M,hs,hm⟩ := compress ((a,b)::R)
      exact ⟨M,restore_order hp (expand a v b hs),hm⟩
  · refine ⟨A,self_support A,fun v => ?_⟩
    by_cases h0 : tails A v = 0
    · exact Or.inl h0
    · exact Or.inr (Nat.eq_zero_of_not_pos (fun h1 => h ⟨v,by omega,h1⟩))
termination_by A.length

def UnitImbalance (A : Arcs V) : Prop :=
  ∀ x, tails A x ≤ heads A x + 1 ∧ heads A x ≤ tails A x + 1

/-- This finite list is a graph of a bijection. A surplus vertex occurs
exactly once on the left and a deficit vertex exactly once on the right.
All other counts are zero, so neither coordinate can be repeated. -/
def Matching (A M : Arcs V) : Prop :=
  ∀ x, tails M x = (if heads A x < tails A x then 1 else 0) ∧
       heads M x = (if tails A x < heads A x then 1 else 0)

/-- Switch lemma for arbitrary finite lists, with loops and multiplicities.
The selector is allowed to depend on either endpoint or both endpoints. -/
theorem switch_lemma (A : Arcs V) (hu : UnitImbalance A) :
    ∃ M, Matching A M ∧ ∀ pick : V × V → Bool,
      ∃ B, Flip A B ∧ Changes A B (M.filter pick) := by
  obtain ⟨M,hs,h⟩ := compress A
  refine ⟨M,fun x => ?_,hs.2⟩
  have hc := hs.1 x
  have he := h x
  have hd := hu x
  split <;> split <;> omega

theorem nodup_if_once (xs : List V) (h : ∀ x, xs.count x ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons]
    constructor
    · have h' := h x
      rw [List.count_cons_self] at h'
      exact List.count_eq_zero.mp (by omega)
    · apply ih
      intro y
      have h' := h y
      rw [List.count_cons] at h'
      omega

/-- Subsets are represented by a predicate on the ordered endpoint pair.
In particular, pick can test only the excess row, or only the deficit row. -/
def touches (M : Arcs V) (pick : V × V → Bool) (x : V) : Prop :=
  ∃ e, e ∈ M ∧ pick e = true ∧ (e.1 = x ∨ e.2 = x)

theorem touches_iff (M : Arcs V) (pick : V × V → Bool) (x : V) :
    touches M pick x ↔ 0 < tails (M.filter pick) x ∨ 0 < heads (M.filter pick) x := by
  rw [tails, heads, List.count_pos_iff, List.count_pos_iff, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨e,he,hp,ha | hb⟩
    · exact Or.inl ⟨e, List.mem_filter.mpr ⟨he,hp⟩,ha⟩
    · exact Or.inr ⟨e, List.mem_filter.mpr ⟨he,hp⟩,hb⟩
  · rintro (⟨e,he,ha⟩ | ⟨e,he,hb⟩)
    · exact ⟨e,(List.mem_filter.mp he).1,(List.mem_filter.mp he).2,Or.inl ha⟩
    · exact ⟨e,(List.mem_filter.mp he).1,(List.mem_filter.mp he).2,Or.inr hb⟩

theorem simultaneous_switch (A : Arcs V) (hu : UnitImbalance A) :
    ∃ M, Matching A M ∧ (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup ∧
      ∀ pick : V × V → Bool, ∃ B, Flip A B ∧ ∀ x,
        (touches M pick x → tails B x = heads A x ∧ heads B x = tails A x) ∧
        (¬touches M pick x → tails B x = tails A x ∧ heads B x = heads A x) := by
  obtain ⟨M,hm,h⟩ := switch_lemma A hu
  refine ⟨M,hm, nodup_if_once _ ?_, nodup_if_once _ ?_, fun pick => ?_⟩
  · intro x
    change tails M x ≤ 1
    rw [(hm x).1]
    split <;> omega
  · intro x
    change heads M x ≤ 1
    rw [(hm x).2]
    split <;> omega
  · obtain ⟨B,hf,hb⟩ := h pick
    refine ⟨B,hf,fun x => ?_⟩
    have hr : (M.filter pick).Sublist M := List.filter_sublist
    have ht : tails (M.filter pick) x ≤ tails M x := (hr.map Prod.fst).count_le x
    have hh : heads (M.filter pick) x ≤ heads M x := (hr.map Prod.snd).count_le x
    rw [(hm x).1] at ht
    rw [(hm x).2] at hh
    have h₁ := hu x
    have h₂ := hb x
    rw [touches_iff]
    split at ht <;> split at hh <;> omega

end Petrov

#print axioms Petrov.simultaneous_switch
