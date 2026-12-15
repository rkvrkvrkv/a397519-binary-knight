import SingleZero

/-!
# A reduction of one-parity occurrence to recurrence of the pair {0,2}

This formalizes the propagation step of Section 4 in one-parity.pdf.
The starting recurrence is an explicit hypothesis. Its frequency proof
in Sections 2–3 of that paper is outside the scope of this file.
-/

namespace Knight.Parity

def OftenFree (a : Nat → Nat) (P : Nat → Prop) : Prop :=
  ∀ T, ∃ t, T ≤ t ∧ ∀ j, P j → Free a t j

def Pure (v : Nat) : Prop :=
  ∃ parity : Nat, ∀ i, ZeroBit v i → i % 2 = parity % 2

def Stripe (k j : Nat) : Prop := j < k ∧ j % 2 ≠ k % 2

def Seed (a : Nat → Nat) : Prop :=
  ∀ T, ∃ t, T ≤ t ∧ Free a t 0 ∧ Free a t 2

theorem mask (P : Nat → Prop) (k : Nat) :
    ∃ m : Nat, m < 2^k ∧ ∀ j, m.testBit j = true ↔ j < k ∧ P j := by
  induction k with
  | zero =>
    refine ⟨0, by decide, ?_⟩
    intro j
    rw [Nat.testBit_lt_two_pow (Nat.two_pow_pos j)]
    simp
  | succ k ih =>
    obtain ⟨m, hm, bits⟩ := ih
    by_cases h : P k
    · refine ⟨2^k+m, by rw [Nat.pow_succ]; omega, ?_⟩
      intro j
      by_cases hj : j < k
      · rw [Nat.testBit_two_pow_add_gt hj, bits]
        simp [hj, show j < k+1 by omega]
      by_cases ej : j = k
      · subst j
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm]
        simp [h]
      have lg : 2^k + m < 2^j := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show k+1 ≤ j by omega)
        rw [Nat.pow_succ] at this
        omega
      rw [Nat.testBit_lt_two_pow lg]
      simp [show ¬ j < k+1 by omega]
    · refine ⟨m, by rw [Nat.pow_succ]; omega, ?_⟩
      intro j
      rw [bits]
      by_cases e : j = k
      · subst j; simp [h]
      · have : j < k ↔ j < k+1 := by omega
        rw [this]

/-- Pad an arbitrary bounded zero pattern by leading ones to exceed B. -/
theorem word (P : Nat → Prop) (k B : Nat) (bounded : ∀ j, P j → j < k) :
    ∃ v, B < v ∧ ∀ j, ZeroBit v j ↔ P j := by
  obtain ⟨m, hm, bits⟩ := mask P k
  let w := 2^k+B+k+2^k+2
  have pos := Nat.two_pow_pos k
  have hw : 2^k+B+k+2^k+2 ≤ w := Nat.le_refl _
  have lt := Nat.lt_two_pow_self (n := w)
  let v := 2^w - (m+1)
  have hv : 2^k ≤ v := by unfold v; omega
  have hn : v ≠ 0 := by omega
  have upper : v.log2 < w := (Nat.log2_lt hn).2 (by unfold v; omega)
  have lower : k ≤ v.log2 := (Nat.le_log2 hn).2 hv
  refine ⟨v, by unfold v; omega, ?_⟩
  intro j
  have bit : v.testBit j = (decide (j < w) && !m.testBit j) :=
    Nat.testBit_two_pow_sub_succ (by omega : m < 2^w) j
  constructor
  · rintro ⟨hj, e⟩
    rw [bit, decide_eq_true (by omega)] at e
    have mt : m.testBit j = true := by simpa using e
    exact ((bits j).1 mt).2
  · intro p
    have h := bounded j p
    refine ⟨by omega, ?_⟩
    rw [bit, (bits j).2 ⟨h,p⟩]
    simp

variable {a : Nat → Nat}

theorem exactRow (g : Greedy a) {P : Nat → Prop} (k : Nat)
    (bounded : ∀ j, P j → j < k) (often : OftenFree a P) (T : Nat) :
    ∃ t, T ≤ t ∧ ∀ j, Z a t j ↔ P j := by
  obtain ⟨B,hB⟩ := finiteBound a T
  obtain ⟨v,hv,bits⟩ := word P k B bounded
  have hit : ∃ t, a t = v := by
    apply occursWhenFree g
    intro L
    obtain ⟨t, h, f⟩ := often L
    exact ⟨t, h, fun j hz => f j ((bits j).1 hz)⟩
  obtain ⟨t, e⟩ := hit
  refine ⟨t, ?_, ?_⟩
  · by_cases s : t < T
    · have := hB t s
      omega
    · omega
  · unfold Z
    rw [e]
    exact bits

theorem extend (g : Greedy a) (k : Nat) (hk : 3 ≤ k)
    (h : OftenFree a (Stripe k)) : OftenFree a (Stripe (k+1)) := by
  intro T
  obtain ⟨t, ht, row⟩ := exactRow g k (fun _ x => x.1) h (T+1)
  refine ⟨t+1, by omega, ?_⟩
  intro j hj r hr i z atk
  unfold Stripe at hj
  rcases atk with ⟨e, d⟩ | ⟨e, d⟩ <;> unfold gap at d
  · have re : r = t := by omega
    subst r
    have hi := (row i).1 z
    unfold Stripe at hi
    omega
  · have re : r+1 = t := by omega
    have step : ∃ l, Stripe k l ∧ (i+2 = l ∨ l+2 = i) := by
      by_cases hi : 2 ≤ i
      · exact ⟨i-2, by unfold Stripe; omega, by omega⟩
      · exact ⟨i+2, by unfold Stripe; omega, by omega⟩
    obtain ⟨l, hl, dist⟩ := step
    have zz : Z a (r+1) l := by rw [re]; exact (row l).2 hl
    exact oneApart g z zz dist

theorem stripes (g : Greedy a) (seed : Seed a) (k : Nat) (hk : 3 ≤ k) :
    OftenFree a (Stripe k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 2
    · subst k
      intro T
      obtain ⟨t, ht, h0, h2⟩ := seed T
      refine ⟨t, ht, ?_⟩
      intro j hj
      unfold Stripe at hj
      rcases (show j = 0 ∨ j = 2 by omega) with rfl | rfl
      · exact h0
      · exact h2
    · exact extend g k (by omega) (ih (by omega))

theorem pure_of_seed (g : Greedy a) (seed : Seed a) (v : Nat) (hp : Pure v) :
    ∃ n, a n = v := by
  obtain ⟨p,hp⟩ := hp
  let k := 2*v.log2+4+(p+1)%2
  apply occursWhenFree g
  intro T
  obtain ⟨t,ht,free⟩ := stripes g seed k (by unfold k; omega) T
  refine ⟨t, ht, ?_⟩
  intro j hz
  have := hp j hz
  have := hz.1
  apply free
  unfold Stripe k
  omega

theorem reduction (g : Greedy a) :
    Seed a ↔ ∀ v, Pure v → ∃ t, a t = v := by
  refine ⟨pure_of_seed g, ?_⟩
  intro all T
  obtain ⟨B,hB⟩ := finiteBound a T
  obtain ⟨v,hv,pat⟩ := word (fun i => i = 0 ∨ i = 2) 3 B (by intros; omega)
  have pv : Pure v := by
    refine ⟨0, ?_⟩
    intro i hi
    have := (pat i).1 hi
    omega
  obtain ⟨t, ht⟩ := all v pv
  refine ⟨t, ?_, legal g ?_, legal g ?_⟩
  · by_cases s : t < T
    · have := hB t s
      omega
    · omega
  · unfold Z; rw [ht]; exact (pat 0).2 (.inl rfl)
  · unfold Z; rw [ht]; exact (pat 2).2 (.inr rfl)

end Knight.Parity

#print axioms Knight.Parity.reduction
