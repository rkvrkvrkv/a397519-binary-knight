import Base

/-!
Digit trees with a delayed forced choice, and simultaneous two-coordinate
trees missing one branch. Bounds are given by injections into intervals
of naturals, without assuming that the leaf type itself is finite.
-/
namespace DP

variable {α : Type}

/-- Within each prefix at least one branch fixes the bit s places later.
A missing branch satisfies this condition vacuously. -/
def Forced (S : α → Prop) (v : α → Nat → Bool) (m s : Nat) : Prop :=
  ∀ i, i + s < m → ∀ x, S x → ∃ b : Bool, ∀ y z, S y → S z →
    Agree v x y i → Agree v x z i → v y i = b → v z i = b → v y (i+s) = v z (i+s)

namespace Tree

variable {S : α → Prop} {v u : α → Nat → Bool} {m s i : Nat}

theorem concat_lt {a b d e : Nat} (ha : a < d) (hb : b < e) :
    d * b + a < d * e := by
  calc d * b + a < d * b + d := Nat.add_lt_add_left ha _
       _ = d * (b + 1) := (Nat.mul_succ _ _).symm
       _ ≤ d * e := Nat.mul_le_mul_left _ hb

theorem concat_eq {a b c d e : Nat} (ha : a < d) (hc : c < d)
    (he : d * b + a = d * e + c) : a = c ∧ b = e := by
  have hh := congrArg (· % d) he
  dsimp only at hh
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hh
  subst c
  exact ⟨rfl, Nat.mul_left_cancel (by omega) (Nat.add_right_cancel he)⟩

/-- A fixed alphabet tape of length m. -/
theorem tape (S : α → Prop) (r m : Nat) (digit : α → Nat → Nat)
    (h : ∀ x, S x → ∀ i, i < m → digit x i < r) :
    ∃ f : α → Nat, (∀ x, S x → f x < r^m) ∧
      ∀ x y, S x → S y → f x = f y → ∀ i, i < m → digit x i = digit y i := by
  induction m with
  | zero =>
    exact ⟨fun _ => 0, fun _ _ => by simp, fun _ _ _ _ _ _ hi => by omega⟩
  | succ m ih =>
    obtain ⟨f, bound, decode⟩ := ih (fun x hx i hi => h x hx i (by omega))
    refine ⟨fun x => r * f x + digit x m, ?_, ?_⟩
    · intro x hx
      rw [Nat.pow_succ, Nat.mul_comm]
      exact concat_lt (h x hx m (by omega)) (bound x hx)
    · intro x y hx hy he i hi
      have hh := concat_eq (h x hx m (by omega)) (h y hy m (by omega)) he
      by_cases him : i = m
      · subst i
        exact hh.1
      · exact decode x y hx hy hh.2 i (by omega)

theorem agree_trans_left {x y z : α} (e : Agree v x y i) (h : Agree v x z i) :
    Agree v y z i := fun j hj => (e j hj).symm.trans (h j hj)

theorem agree_trans {x y z : α} (e : Agree v x y i) (h : Agree v y z i) :
    Agree v x z i := fun j hj => (e j hj).trans (h j hj)

def fixes (S : α → Prop) (v : α → Nat → Bool) (s : Nat) (x : α) (i : Nat)
    (b : Bool) : Prop :=
  ∀ y z, S y → S z → Agree v x y i → Agree v x z i → v y i = b → v z i = b →
    v y (i+s) = v z (i+s)

/-- Pick true in a tie. The decision depends only on the prefix. -/
noncomputable def selected (S : α → Prop) (v : α → Nat → Bool) (s : Nat) (x : α)
    (i : Nat) : Bool := by
  classical
  exact decide (fixes S v s x i true)

theorem selected_congr {x y : α} (e : Agree v x y i) :
    selected S v s x i = selected S v s y i := by
  classical
  have he : fixes S v s x i true = fixes S v s y i true := by
    apply propext
    constructor
    · intro h a b ha hb ea eb
      exact h a b ha hb (agree_trans e ea) (agree_trans e eb)
    · intro h a b ha hb ea eb
      exact h a b ha hb (agree_trans_left e ea) (agree_trans_left e eb)
  simp only [selected, decide_eq_decide, he]

theorem selected_fixes (h : Forced S v m s) (hi : i+s < m) {x : α} (hx : S x) :
    fixes S v s x i (selected S v s x i) := by
  classical
  obtain ⟨b, hb⟩ := h i hi x hx
  change fixes S v s x i b at hb
  by_cases hh : fixes S v s x i true
  · simp [selected, hh]
  · cases b with
    | false => simpa [selected, hh] using hb
    | true => contradiction

/-- A singleton edge always receives label zero. -/
noncomputable def mark (S : α → Prop) (v : α → Nat → Bool) (s : Nat) (x : α)
    (i : Nat) : Bool := by
  classical
  exact decide (v x i = selected S v s x i ∧ ∃ y, S y ∧ Agree v x y i ∧ v x i ≠ v y i)

theorem mark_iff {x : α} : mark S v s x i = true ↔
    v x i = selected S v s x i ∧ ∃ y, S y ∧ Agree v x y i ∧ v x i ≠ v y i := by
  classical
  simp only [mark, decide_eq_true_eq]

theorem mark_decode {x y : α} (hx : S x) (hy : S y)
    (e : Agree (mark S v s) x y m) : Agree v x y m := by
  suffices q : ∀ i, i ≤ m → Agree v x y i from q m (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _ _ hi; omega
  | succ i ih =>
    intro hi
    have eq := ih (by omega)
    have at_i : v x i = v y i := by
      by_cases hxy : v x i = v y i
      · exact hxy
      have hc : selected S v s x i = selected S v s y i := selected_congr eq
      have ei := e i (by omega)
      by_cases hsel : v x i = selected S v s x i
      · have hm : mark S v s x i = true := mark_iff.mpr ⟨hsel, y, hy, eq, hxy⟩
        rw [ei] at hm
        exact (hsel.trans hc).trans (mark_iff.mp hm).1.symm
      · have hsy : v y i = selected S v s y i := by
          rw [← hc]
          cases ef : v x i <;> cases eg : v y i <;> cases eh : selected S v s x i <;>
            simp_all
        have hm : mark S v s y i = true :=
          mark_iff.mpr ⟨hsy, x, hx, fun j hj => (eq j hj).symm, Ne.symm hxy⟩
        rw [← ei] at hm
        exact ((mark_iff.mp hm).1.trans hc).trans hsy.symm
    intro j hj
    by_cases hji : j = i
    · subst j; exact at_i
    · exact eq j (by omega)

theorem mark_separated (h : Forced S v m s) (hs : 0 < s) {x : α} (hx : S x)
    (hi : i + s < m) (hm : mark S v s x i = true) : mark S v s x (i+s) ≠ true := by
  intro hn
  obtain ⟨_, y, hy, eq, ne⟩ := mark_iff.mp hn
  have sel := (mark_iff.mp hm).1
  exact ne (selected_fixes h hi hx x y hx hy (fun _ _ => rfl)
    (fun j hj => eq j (by omega)) sel ((eq i (by omega)).symm.trans sel))

end Tree

theorem bit_prefix (S : α → Prop) (v : α → Nat → Bool) (m : Nat) :
    ∃ f : α → Nat, (∀ x, S x → f x < 2^m) ∧
      ∀ x y, S x → S y → f x = f y → Agree v x y m := by
  obtain ⟨f, hb, hd⟩ := Tree.tape S 2 m (fun x i => (v x i).toNat)
    (fun _ _ _ _ => Bool.toNat_lt _)
  refine ⟨f, hb, ?_⟩
  intro x y hx hy he i hi
  have h : (v x i).toNat = (v y i).toNat := hd x y hx hy he i hi
  cases ef : v x i <;> cases eg : v y i <;> simp_all

namespace Tree
variable {S : α → Prop} {v u : α → Nat → Bool} {m s i : Nat}

theorem tri_lt {a b : Bool} (h : a = true → b ≠ true) :
    2 * a.toNat + b.toNat < 3 := by
  cases a <;> cases b <;> simp_all

theorem tri_inj {a b c d : Bool} (h : 2 * a.toNat + b.toNat = 2 * c.toNat + d.toNat) :
    a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Pair positions 0 through r−1 with those s places later.
The middle s−r positions remain ordinary binary choices. -/
theorem partial_block {r : Nat} (hr : r ≤ s)
    (h : ∀ x, S x → ∀ i, i < r → v x i = true → v x (i+s) ≠ true) :
    ∃ f : α → Nat, (∀ x, S x → f x < 3^r * 2^(s-r)) ∧
      ∀ x y, S x → S y → f x = f y → Agree v x y (s+r) := by
  obtain ⟨f, fb, fd⟩ := tape S 3 r
    (fun x i => 2 * (v x i).toNat + (v x (i+s)).toNat)
    (fun x hx i hi => tri_lt (h x hx i hi))
  obtain ⟨g, gb, gd⟩ := bit_prefix S (fun x i => v x (r+i)) (s-r)
  refine ⟨fun x => 3^r * g x + f x, fun x hx => concat_lt (fb x hx) (gb x hx), ?_⟩
  intro x y hx hy he i hi
  obtain ⟨ef, eg⟩ := concat_eq (fb x hx) (fb y hy) he
  by_cases hir : i < r
  · exact (tri_inj (fd x y hx hy ef i hir)).1
  by_cases his : i < s
  · have hh : v x (r + (i-r)) = v y (r + (i-r)) := gd x y hx hy eg (i-r) (by omega)
    rw [show r + (i-r) = i by omega] at hh
    exact hh
  · have hh := (tri_inj (fd x y hx hy ef (i-s) (by omega))).2
    rw [show (i-s) + s = i by omega] at hh
    exact hh

theorem block_size {m r l s : Nat} (h : m = 2*r+l) (hl : l ≤ s) :
    (3^r * 2^l) * (3^r * 2^l) * 3^s ≤ 3^m * 4^s := by
  have sq : 2^l * 2^l = 4^l := (Nat.mul_pow 2 2 l).symm
  have he : s = l + (s-l) := by omega
  calc (3^r * 2^l) * (3^r * 2^l) * 3^s
       = 3^(2*r + l) * (4^l * 3^(s-l)) := by
          conv => lhs; arg 2; rw [he, Nat.pow_add]
          rw [Nat.two_mul, Nat.pow_add, Nat.pow_add, ← sq]
          ac_rfl
       _ ≤ 3^(2*r + l) * (4^l * 4^(s-l)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
       _ = 3^m * 4^s := by rw [← Nat.pow_add, ← he, h]

theorem separated_prefix (hs : 0 < s)
    (h : ∀ x, S x → ∀ i, i+s < m → v x i = true → v x (i+s) ≠ true) :
    ∃ T : Nat, T*T*3^s ≤ 3^m*4^s ∧ ∃ f : α → Nat, (∀ x, S x → f x < T) ∧
      ∀ x y, S x → S y → f x = f y → Agree v x y m := by
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    by_cases hsmall : m < s
    · have hsize := block_size (m := m) (r := 0) (l := m) (s := s) (by omega) (by omega)
      exact ⟨2^m, by simpa using hsize, bit_prefix S v m⟩
    by_cases hmid : m ≤ 2*s
    · have hr : m-s ≤ s := by omega
      have hh := partial_block (S := S) (v := v) hr
        (fun x hx i hi => h x hx i (by omega))
      rw [show s + (m-s) = m by omega] at hh
      exact ⟨_, block_size (m := m) (r := m-s) (l := s-(m-s)) (by omega) (by omega), hh⟩
    · obtain ⟨f, fb, fd⟩ := partial_block (S := S) (v := v) (Nat.le_refl s)
        (fun x hx i hi => h x hx i (by omega))
      simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at fb
      let tail := fun x j => v x (s+s+j)
      have th : ∀ x, S x → ∀ i, i+s < m-(s+s) → tail x i = true → tail x (i+s) ≠ true := by
        intro x hx i hi
        dsimp only [tail]
        rw [← Nat.add_assoc]
        exact h x hx _ (by omega)
      obtain ⟨T, hp, g, gb, gd⟩ := ih (m-(s+s)) (by omega) th
      refine ⟨3^s * T, ?_, fun x => 3^s * g x + f x, fun x hx => concat_lt (fb x hx) (gb x hx), ?_⟩
      · calc (3^s * T) * (3^s * T) * 3^s
             = (3^s * 3^s) * (T*T*3^s) := by ac_rfl
             _ ≤ (3^s * 3^s) * (3^(m-(s+s)) * 4^s) := Nat.mul_le_mul_left _ hp
             _ = 3^m * 4^s := by
               rw [← Nat.pow_add, ← Nat.mul_assoc, ← Nat.pow_add,
                   show s+s+(m-(s+s)) = m by omega]
      · intro x y hx hy he i hi
        obtain ⟨ef, eg⟩ := concat_eq (fb x hx) (fb y hy) he
        by_cases hit : i < s+s
        · exact fd x y hx hy ef i hit
        · have e := gd x y hx hy eg (i-(s+s)) (by omega)
          dsimp only [tail] at e
          rw [show s+s+(i-(s+s)) = i by omega] at e
          exact e

end Tree

variable {S : α → Prop} {v u : α → Nat → Bool} {m s : Nat}

theorem shifted_prefix (hs : 0 < s) (h : Forced S v m s) :
    ∃ T : Nat, T*T*3^s ≤ 3^m*4^s ∧ ∃ f : α → Nat, (∀ x, S x → f x < T) ∧
      ∀ x y, S x → S y → f x = f y → Agree v x y m := by
  obtain ⟨T, hp, f, fb, fd⟩ := Tree.separated_prefix (m := m) (S := S) (v := Tree.mark S v s) hs
    (fun _ hx _ hi => Tree.mark_separated h hs hx hi)
  exact ⟨T, hp, f, fb, fun x y hx hy he => Tree.mark_decode hx hy (fd x y hx hy he)⟩

theorem shifted_codes (hs : 0 < s) (h : Forced S v m s)
    (sep : ∀ x y, S x → S y → Agree v x y m → x = y) :
    ∃ T : Nat, T*T*3^s ≤ 3^m*4^s ∧ Codes S T := by
  obtain ⟨T, hp, f, fb, fd⟩ := shifted_prefix hs h
  exact ⟨T, hp, f, fb, fun x y hx hy he => sep x y hx hy (fd x y hx hy he)⟩

namespace Tree

def missing (S : α → Prop) (u v : α → Nat → Bool) (x : α) (i : Nat)
    (p : Bool × Bool) : Prop :=
  ∀ y, S y → Agree u x y i → Agree v x y i → u y i = p.1 → v y i ≠ p.2

noncomputable def omitPair (S : α → Prop) (u v : α → Nat → Bool) (x : α)
    (i : Nat) : Bool × Bool := Classical.epsilon (missing S u v x i)

theorem omitPair_congr {x y : α} {i : Nat} (eu : Agree u x y i) (ev : Agree v x y i) :
    omitPair S u v x i = omitPair S u v y i := by
  apply congrArg Classical.epsilon
  funext p
  apply propext
  constructor
  · intro h z hz fu fv
    exact h z hz (agree_trans eu fu) (agree_trans ev fv)
  · intro h z hz fu fv
    exact h z hz (agree_trans_left eu fu) (agree_trans_left ev fv)

def against (p : Bool × Bool) (a b : Bool) : Nat :=
  2 * (a == p.1).toNat + (b == p.2).toNat

theorem against_lt {p : Bool × Bool} {a b : Bool} (h : a = p.1 → b ≠ p.2) :
    against p a b < 3 := by
  exact tri_lt (fun ha hb => h (beq_iff_eq.mp ha) (beq_iff_eq.mp hb))

theorem beq_inj {a b c : Bool} (h : (a == c) = (b == c)) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem against_inj {p : Bool × Bool} {a b c d : Bool} (h : against p a b = against p c d) :
    a = c ∧ b = d := by
  have hh := tri_inj h
  exact ⟨beq_inj hh.1, beq_inj hh.2⟩

end Tree

/-- Two bit streams with one unavailable joint choice at every prefix
can be recovered up to length m from m ternary digits. -/
theorem pair_prefix
    (h : ∀ i, i < m → ∀ x, S x → ∃ a b : Bool, ∀ y, S y → Agree u x y i →
      Agree v x y i → u y i = a → v y i ≠ b) :
    ∃ f : α → Nat, (∀ x, S x → f x < 3^m) ∧
      ∀ x y, S x → S y → f x = f y → Agree u x y m ∧ Agree v x y m := by
  let digit := fun x i => Tree.against (Tree.omitPair S u v x i) (u x i) (v x i)
  have bd : ∀ x, S x → ∀ i, i < m → digit x i < 3 := by
    intro x hx i hi
    have hex : ∃ p, Tree.missing S u v x i p := by
      obtain ⟨a, b, hab⟩ := h i hi x hx
      exact ⟨(a,b), hab⟩
    have miss : Tree.missing S u v x i (Tree.omitPair S u v x i) := Classical.epsilon_spec hex
    exact Tree.against_lt (miss x hx (fun _ _ => rfl) (fun _ _ => rfl))
  obtain ⟨f, fb, fd⟩ := Tree.tape S 3 m digit bd
  refine ⟨f, fb, ?_⟩
  intro x y hx hy he
  suffices q : ∀ i, i ≤ m → Agree u x y i ∧ Agree v x y i from q m (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _; exact ⟨fun _ hi => by omega, fun _ hi => by omega⟩
  | succ i ih =>
    intro hi
    obtain ⟨ea, eb⟩ := ih (by omega)
    have hc : Tree.omitPair S u v x i = Tree.omitPair S u v y i := Tree.omitPair_congr ea eb
    have hh := fd x y hx hy he i (by omega)
    dsimp only [digit] at hh
    rw [hc] at hh
    obtain ⟨hu, hv⟩ := Tree.against_inj hh
    constructor
    · intro j hj
      by_cases ji : j = i
      · subst j; exact hu
      · exact ea j (by omega)
    · intro j hj
      by_cases ji : j = i
      · subst j; exact hv
      · exact eb j (by omega)

theorem pair_codes
    (h : ∀ i, i < m → ∀ x, S x → ∃ a b : Bool, ∀ y, S y → Agree u x y i →
      Agree v x y i → u y i = a → v y i ≠ b)
    (sep : ∀ x y, S x → S y → Agree u x y m → Agree v x y m → x = y) :
    Codes S (3^m) := by
  obtain ⟨f, fb, fd⟩ := pair_prefix h
  exact ⟨f, fb, fun x y hx hy he => sep x y hx hy (fd x y hx hy he).1 (fd x y hx hy he).2⟩

end DP
