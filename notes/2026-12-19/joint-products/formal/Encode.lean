import Tree

/-! Composition rules for upper bounds, written as injections. -/

namespace DP

variable {α β : Type} {S : α → Prop} {B : β → Prop} {M N : Nat}

theorem codes_empty (h : ∀ x, ¬ S x) : Codes S N :=
  ⟨fun _ => 0, fun x hx => (h x hx).elim, fun x _ hx => (h x hx).elim⟩

theorem codes_le (hc : Codes S M) (h : M ≤ N) : Codes S N := by
  obtain ⟨f,hf,hi⟩ := hc
  exact ⟨f, fun x hx => Nat.lt_of_lt_of_le (hf x hx) h, hi⟩

theorem interval_codes (n : Nat) : Codes (fun i => i < n) n :=
  ⟨id, fun _ h => h, fun _ _ _ _ h => h⟩

theorem coded_image (hc : Codes S M) (g : α → β)
    (h : ∀ y, B y → ∃ x, S x ∧ g x = y) : Codes B M := by
  classical
  by_cases he : ∃ x, S x
  · obtain ⟨a,_⟩ := he
    have ch (y : β) : ∃ x, B y → S x ∧ g x = y := by
      by_cases hy : B y
      · obtain ⟨x,hx⟩ := h y hy
        exact ⟨x, fun _ => hx⟩
      exact ⟨a, fun b => (hy b).elim⟩
    let j (y : β) := Classical.choose (ch y)
    have hj (y) (hy : B y) : S (j y) ∧ g (j y) = y := Classical.choose_spec (ch y) hy
    obtain ⟨f,hf,hi⟩ := hc
    refine ⟨fun y => f (j y), fun y hy => hf _ (hj y hy).1, ?_⟩
    intro x y hx hy e
    have je := hi _ _ (hj x hx).1 (hj y hy).1 e
    exact (hj x hx).2.symm.trans ((congrArg g je).trans (hj y hy).2)
  · apply codes_empty
    intro y hy
    obtain ⟨x,hx,_⟩ := h y hy
    exact he ⟨x,hx⟩

theorem codes_fibres (g : α → β) (hg : ∀ x, S x → B (g x))
    (hB : Codes B M) (hs : ∀ b, B b → Codes (fun x => S x ∧ g x = b) N) :
    Codes S (M*N) := by
  classical
  obtain ⟨f,hf,hi⟩ := hB
  have h (b : β) : Codes (fun x => S x ∧ g x = b) N := by
    by_cases hb : B b
    · exact hs b hb
    · exact codes_empty (fun x hx => hb (hx.2 ▸ hg x hx.1))
  let j b := Classical.choose (h b)
  have hj (x) (hx : S x) : j (g x) x < N :=
    (Classical.choose_spec (h (g x))).1 x ⟨hx,rfl⟩
  refine ⟨fun x => M*j (g x) x + f (g x), fun x hx =>
    Tree.concat_lt (hf _ (hg x hx)) (hj x hx), ?_⟩
  intro x y hx hy eq
  obtain ⟨pe,qe⟩ := Tree.concat_eq (hf _ (hg x hx)) (hf _ (hg y hy)) eq
  have e := hi _ _ (hg x hx) (hg y hy) pe
  rw [← e] at qe
  exact (Classical.choose_spec (h (g x))).2 x y ⟨hx,rfl⟩ ⟨hy,e.symm⟩ qe

theorem codes_union {F : β → α → Prop} (hB : Codes B M)
    (hc : ∀ b, B b → Codes (F b) N)
    (h : ∀ x, S x → ∃ b, B b ∧ F b x) : Codes S (M*N) := by
  let R (t : β × α) := B t.1 ∧ F t.1 t.2
  have hr : Codes R (M*N) := by
    refine codes_fibres Prod.fst (fun x hx => hx.1) hB ?_
    intro b hb
    refine coded_image (hc b hb) (fun x => (b,x)) ?_
    rintro ⟨a,x⟩ ⟨⟨_,hx⟩,e⟩
    change a = b at e
    subst a
    exact ⟨x,hx,rfl⟩
  refine coded_image hr Prod.snd ?_
  intro x hx
  obtain ⟨b,hb,hbx⟩ := h x hx
  exact ⟨(b,x),⟨hb,hbx⟩,rfl⟩

/-- A common integer bound for all fibres satisfying a numerical test. -/
theorem cap_max (P : Nat → Prop) (h0 : P 0) (n : Nat) :
    ∃ t, t ≤ n ∧ P t ∧ ∀ u, u ≤ n → P u → u ≤ t := by
  classical
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,h0,fun _ e _ => e⟩
  | succ n ih =>
    by_cases e : P (n+1)
    · exact ⟨n+1,Nat.le_refl _,e,fun _ h _ => h⟩
    obtain ⟨t,ht,pt,h⟩ := ih
    refine ⟨t,by omega,pt,?_⟩
    intro u hu pu
    exact h u (by by_cases he : u=n+1; exact (e (he ▸ pu)).elim; omega) pu

theorem cap (P : Nat → Prop) (h0 : P 0) (n : Nat) (hb : ∀ u, P u → u ≤ n) :
    ∃ t, P t ∧ ∀ u, P u → u ≤ t := by
  obtain ⟨t,_,pt,h⟩ := cap_max P h0 n
  exact ⟨t,pt,fun u hu => h u (hb u hu) hu⟩

theorem sq_cap (b d : Nat) (hd : 0 < d) :
    ∃ t : Nat, t*t*d ≤ b ∧ ∀ u : Nat, u*u*d ≤ b → u ≤ t := by
  refine cap (fun t => t*t*d ≤ b) (by simp) b ?_
  intro u hu
  by_cases h : 0 < u
  · exact Nat.le_trans (Nat.le_mul_of_pos_left u h) (Nat.le_trans
      (Nat.le_mul_of_pos_right _ hd) hu)
  · omega

end DP
