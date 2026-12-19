import Encode

/-!
Disjoint interval codes for a finite union of strata.
Summing the decay in the delay variable costs no factor depending
on the digit length. All the inequalities are over natural numbers.
-/

namespace DP.Gen

namespace Series

theorem join {α : Type} {S A B : α → Prop} {a b : Nat}
    (ha : Codes A a) (hb : Codes B b) (hu : ∀ x, S x → A x ∨ B x) :
    Codes S (a+b) := by
  classical
  obtain ⟨f,hf,hi⟩ := ha
  obtain ⟨g,hg,hj⟩ := hb
  refine ⟨fun x => if A x then f x else a + g x, ?_, ?_⟩
  · intro x hx
    dsimp only
    by_cases h : A x
    · rw [if_pos h]; have := hf x h; omega
    · rw [if_neg h]; have := hg x ((hu x hx).resolve_left h); omega
  · intro x y hx hy eq
    dsimp only at eq
    by_cases h : A x <;> by_cases k : A y
    · rw [if_pos h, if_pos k] at eq
      exact hi x y h k eq
    · rw [if_pos h, if_neg k] at eq
      have := hf x h; omega
    · rw [if_neg h, if_pos k] at eq
      have := hf y k; omega
    · rw [if_neg h, if_neg k] at eq
      exact hj x y ((hu x hx).resolve_left h) ((hu y hy).resolve_left k)
        (Nat.add_left_cancel eq)

private theorem ordered {a b : Nat} (h : a ≤ b) : 2 * (a*b) ≤ a*a+b*b := by
  have H := Nat.mul_le_mul_right (b-a) h
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at H
  have h₁ := Nat.mul_le_mul_left a h
  have h₂ := Nat.mul_le_mul_right b h
  omega

/-- 3(a+b)² ≤ 12a² + 4b², by nonnegativity of (3a−b)². -/
theorem weighted (a b : Nat) :
    3*((a+b)*(a+b)) ≤ 12*(a*a)+4*(b*b) := by
  have cross : 2*((3*a)*b) ≤ (3*a)*(3*a) + b*b := by
    rcases Nat.le_total (3*a) b with h | h
    · exact ordered h
    · rw [Nat.mul_comm (3*a) b, Nat.add_comm]
      exact ordered h
  rw [Nat.mul_assoc 3 a b, Nat.mul_mul_mul_comm 3 a 3 a] at cross
  rw [Nat.add_mul, Nat.mul_add a, Nat.mul_add b, Nat.mul_comm b a]
  omega

theorem step {a b M i : Nat} (ha : a*a*27^(i+1) ≤ M*16^(i+1))
    (hb : b*b*27^(i+1) ≤ 12*M*16^(i+1)) :
    (a+b)*(a+b)*27^i ≤ 12*M*16^i := by
  have h := Nat.mul_le_mul_right (27^(i+1)) (weighted a b)
  rw [Nat.add_mul (12*(a*a)), Nat.mul_assoc 3, Nat.mul_assoc 12, Nat.mul_assoc 4] at h
  rw [Nat.pow_succ 16, ← Nat.mul_assoc] at ha
  rw [Nat.pow_succ 16, ← Nat.mul_assoc, Nat.mul_assoc 12] at hb
  rw [Nat.pow_succ 27, ← Nat.mul_assoc ((a+b)*(a+b))] at h
  rw [Nat.mul_assoc 12]
  rw [Nat.pow_succ 27] at ha hb
  omega

end Series

/-- Sum the delay strata, using the factor 16/27 per extra unit
    on squares of the individual code lengths. -/
theorem series_codes12 {α : Type} {S : α → Prop} {M n : Nat} {F : Nat → α → Prop}
    (hu : ∀ x, S x → ∃ s, 0 < s ∧ s ≤ n ∧ F s x)
    (hb : ∀ s, 0 < s → s ≤ n → ∃ l, Codes (F s) l ∧ l*l*27^s ≤ M*16^s) :
    ∃ L, Codes S L ∧ L*L ≤ 12*M := by
  let T (i : Nat) (x : α) := ∃ s, i < s ∧ s ≤ n ∧ F s x
  have tail : ∀ t i : Nat, n ≤ i+t → ∃ l, Codes (T i) l ∧ l*l*27^i ≤ 12*M*16^i := by
    intro t
    induction t with
    | zero =>
      intro i hi
      refine ⟨0,codes_empty ?_,by simp⟩
      rintro x ⟨s,h,h',_⟩
      omega
    | succ t ih =>
      intro i hi
      by_cases he : i < n
      · obtain ⟨a,ca,ha⟩ := hb (i+1) (by omega) he
        obtain ⟨b,cb,hb'⟩ := ih (i+1) (by omega)
        refine ⟨a+b,Series.join ca cb ?_, Series.step ha hb'⟩
        rintro x ⟨s,h,h',hs⟩
        by_cases eq : s=i+1
        · exact Or.inl (eq ▸ hs)
        · exact Or.inr ⟨s,by omega,h',hs⟩
      · refine ⟨0,codes_empty ?_,by simp⟩
        rintro x ⟨s,h,h',_⟩
        omega
  obtain ⟨L,⟨f,hf,hi⟩,hL⟩ := tail n 0 (by omega)
  refine ⟨L,⟨f,fun x hx => hf x (hu x hx),fun x y hx hy => hi x y (hu x hx) (hu y hy)⟩,?_⟩
  simpa using hL

theorem series_codes {α : Type} {S : α → Prop} {M n : Nat} {F : Nat → α → Prop}
    (hu : ∀ x, S x → ∃ s, 0 < s ∧ s ≤ n ∧ F s x)
    (hb : ∀ s, 0 < s → s ≤ n → ∃ l, Codes (F s) l ∧ l*l*27^s ≤ M*16^s) :
    ∃ L, Codes S L ∧ L*L ≤ 16*M := by
  obtain ⟨L,hL,hl⟩ := series_codes12 hu hb
  exact ⟨L,hL,by omega⟩

end DP.Gen
