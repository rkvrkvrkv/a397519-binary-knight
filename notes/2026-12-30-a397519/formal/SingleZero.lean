import Init

/-!
# The single-zero theorem for Shannon's binary knight (OEIS A397519)

Kirill Romashov research project, December 2026. ChatGPT developed the
argument and this Lean implementation. See README.md for references.

The proof below works with the actual natural numbers selected by the
greedy rule. The existence proof is separate from the universal theorem.
All indices are zero-based. The first column is the units bit.
-/

namespace Knight

/-- The displayed bits are indexed from 0 to log2 v inclusive, even for 0. -/
def ZeroBit (v i : Nat) : Prop := i ≤ v.log2 ∧ v.testBit i = false

/-- Natural-number distance, expanded so that the file only needs Init. -/
def gap (i j : Nat) : Nat := i - j + (j - i)

def Attack (r n i j : Nat) : Prop :=
  (n = r + 1 ∧ gap i j = 2) ∨ (n = r + 2 ∧ gap i j = 1)

def Eligible (a : Nat → Nat) (n v : Nat) : Prop :=
  (∀ r < n, a r ≠ v) ∧
  ∀ r < n, ∀ i j, ZeroBit (a r) i → ZeroBit v j → ¬ Attack r n i j

/-- The two clauses of being the least element of the eligible set. -/
def Greedy (a : Nat → Nat) : Prop :=
  ∀ n, Eligible a n (a n) ∧ ∀ v, Eligible a n v → a n ≤ v

def Free (a : Nat → Nat) (n j : Nat) : Prop :=
  ∀ r < n, ∀ i, ZeroBit (a r) i → ¬ Attack r n i j

def Dead (a : Nat → Nat) (j : Nat) : Prop :=
  ∃ N, ∀ n, N ≤ n → ¬ Free a n j

abbrev Z (a : Nat → Nat) (n j : Nat) := ZeroBit (a n) j

variable {a : Nat → Nat}

theorem distinct (g : Greedy a) {m n : Nat} (h : a m = a n) : m = n := by
  by_cases e : m < n
  · exact False.elim ((g n).1.1 m e h)
  by_cases f : n < m
  · exact False.elim ((g m).1.1 n f h.symm)
  omega

theorem legal (g : Greedy a) {n j : Nat} (h : Z a n j) : Free a n j := by
  intro r hr i hi
  exact (g n).1.2 r hr i j hi h

theorem earlier (g : Greedy a) {n v : Nat} (small : v < a n)
    (ok : ∀ i, ZeroBit v i → Free a n i) : ∃ r, r < n ∧ a r = v := by
  apply Classical.byContradiction
  intro miss
  have h : Eligible a n v :=
    ⟨fun r hr e => miss ⟨r, hr, e⟩, fun r hr i j hi hj => ok j hj r hr i hi⟩
  exact Nat.not_le.mpr small ((g n).2 v h)

/-- An injective trajectory eventually stays above any fixed bound. -/
theorem lateLarge (g : Greedy a) (B : Nat) :
    ∃ T, ∀ t, T ≤ t → B ≤ a t := by
  induction B with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨T, ht⟩ := ih
    by_cases h : ∃ r, a r = B
    · obtain ⟨r, hr⟩ := h
      refine ⟨T + r + 1, ?_⟩
      intro t e
      have := ht t (by omega)
      have ne : a t ≠ B := fun eq => by
        have := distinct g (eq.trans hr.symm)
        omega
      omega
    · refine ⟨T, ?_⟩
      intro t e
      have := ht t e
      have ne : a t ≠ B := fun eq => h ⟨t, eq⟩
      omega

theorem finiteBound (a : Nat → Nat) (N : Nat) :
    ∃ b, ∀ r < N, a r ≤ b := by
  induction N with
  | zero => exact ⟨0, fun _ h => by omega⟩
  | succ N ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b + a N, ?_⟩
    intro r hr
    by_cases h : r = N
    · subst r
      omega
    · have := hb r (by omega)
      omega

theorem clean (w : Nat) (hw : 0 < w) (i : Nat) : ¬ ZeroBit (2^w-1) i := by
  have big := Nat.lt_two_pow_self (n := w)
  have ls : (2^w-1 : Nat).log2 < w := (Nat.log2_lt (by omega)).2 (by omega)
  rintro ⟨hi, h⟩
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)] at h
  contradiction

theorem occursWhenFree (g : Greedy a) (v : Nat)
    (ok : ∀ T, ∃ t, T ≤ t ∧ ∀ j, ZeroBit v j → Free a t j) :
    ∃ n, a n = v := by
  obtain ⟨T, ht⟩ := lateLarge g (v + 1)
  obtain ⟨t, h, hh⟩ := ok T
  obtain ⟨r, _, hr⟩ := earlier g (n := t) (v := v) (ht t h) hh
  exact ⟨r, hr⟩

theorem allOnes (g : Greedy a) (w : Nat) (hw : 0 < w) :
    ∃ n, a n = 2^w-1 :=
  occursWhenFree g _ (fun t => ⟨t, Nat.le_refl _, fun i h => False.elim (clean w hw i h)⟩)

/-- The only possible zero of this number is in column j. -/
theorem onlyZero {j w : Nat} (hj : j < w) {i : Nat}
    (h : ZeroBit (2^w - (2^j + 1)) i) : i = j := by
  have lt := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).2 hj
  have powpos := Nat.two_pow_pos j
  have hi : i < w := by
    by_cases e : 2^w - (2^j + 1) = 0
    · rw [e] at h
      have z := Nat.log2_zero
      have := h.1
      omega
    · exact Nat.lt_of_le_of_lt h.1 ((Nat.log2_lt e).2 (by omega))
  have b := h.2
  rw [Nat.testBit_two_pow_sub_succ lt, Nat.testBit_two_pow, decide_eq_true hi] at b
  by_cases e : j = i
  · exact e.symm
  · simp [e] at b

theorem singleOccurs (g : Greedy a) {j : Nat} (live : ¬ Dead a j)
    (w : Nat) (hj : j < w) : ∃ n, a n = 2^w - (2^j + 1) := by
  apply occursWhenFree g
  intro T
  apply Classical.byContradiction
  intro bad
  apply live
  refine ⟨T, ?_⟩
  intro t ht f
  apply bad
  refine ⟨t, ht, ?_⟩
  intro i hi
  rw [onlyZero hj hi]
  exact f

theorem lateSingleton (g : Greedy a) {j : Nat} (live : ¬ Dead a j) (T : Nat) :
    ∃ n, T ≤ n ∧ Z a n j ∧ ∀ i, Z a n i → i = j := by
  obtain ⟨b, hb⟩ := finiteBound a T
  have powpos := Nat.two_pow_pos j
  let w := b + 2^j + 3 + j
  have hj : j < w := by unfold w; omega
  have lt := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).2 hj
  have tall := Nat.lt_two_pow_self (n := w)
  have hv : b < 2^w - (2^j+1) := by unfold w at *; omega
  have hh : 2^j ≤ 2^w - (2^j+1) := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show j+1 ≤ w by omega)
    rw [Nat.pow_succ] at this
    have h2 := Nat.pow_le_pow_right (n := 2) (by decide)
      (show j+2 ≤ w by unfold w; omega)
    rw [Nat.pow_succ, Nat.pow_succ] at h2
    have := Nat.two_pow_pos j
    omega
  obtain ⟨n, hn⟩ := singleOccurs g live w hj
  have t : T ≤ n := by
    by_cases e : n < T
    · have := hb n e
      omega
    · omega
  refine ⟨n, t, ?_, ?_⟩
  · unfold Z
    rw [hn]
    refine ⟨(Nat.le_log2 (by omega)).2 hh, ?_⟩
    rw [Nat.testBit_two_pow_sub_succ lt, Nat.testBit_two_pow_self]
    simp
  · intro i hi
    unfold Z at hi
    rw [hn] at hi
    exact onlyZero hj hi

/-! ## Existence and uniqueness of the greedy sequence -/

private theorem hasLeast (p : Nat → Prop) (x : Nat) (hx : p x) :
    ∃ y, p y ∧ ∀ z, p z → y ≤ z := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : ∃ z, z < x ∧ p z
    · obtain ⟨z, hz, hp⟩ := h
      exact ih z hz hp
    · refine ⟨x, hx, ?_⟩
      intro z hp
      exact Nat.le_of_not_lt (fun hz => h ⟨z, hz, hp⟩)

private theorem nextExists (a : Nat → Nat) (n : Nat) :
    ∃ y, Eligible a n y ∧ ∀ z, Eligible a n z → y ≤ z := by
  obtain ⟨b, hb⟩ := finiteBound a n
  apply hasLeast _ (2^(b+2)-1)
  constructor
  · intro r hr
    have := hb r hr
    have := Nat.lt_two_pow_self (n := b+2)
    omega
  · intro r hr i j hi hj
    exact False.elim (clean (b+2) (by omega) j hj)

noncomputable def shannon (n : Nat) : Nat :=
  Classical.choose (nextExists (fun r => if _h : r < n then shannon r else 0) n)
termination_by n

theorem sameHistory {a b : Nat → Nat} {n v : Nat}
    (h : ∀ r < n, a r = b r) (ha : Eligible a n v) : Eligible b n v := by
  constructor
  · intro r hr
    rw [← h r hr]
    exact ha.1 r hr
  · intro r hr i j hi hj
    rw [← h r hr] at hi
    exact ha.2 r hr i j hi hj

theorem shannon_greedy : Greedy shannon := by
  intro n
  let past := fun r => if r < n then shannon r else 0
  have eq : ∀ r < n, past r = shannon r := fun r hr => if_pos hr
  have hn : shannon n = Classical.choose (nextExists past n) := by
    rw [shannon]
  rw [hn]
  have h := Classical.choose_spec (nextExists past n)
  exact ⟨sameHistory eq h.1, fun v hv =>
    h.2 v (sameHistory (fun r hr => (eq r hr).symm) hv)⟩

theorem unique {a b : Nat → Nat} (ga : Greedy a) (gb : Greedy b) : a = b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    exact Nat.le_antisymm
      ((ga n).2 _ (sameHistory (fun r hr => (ih r hr).symm) (gb n).1))
      ((gb n).2 _ (sameHistory ih (ga n).1))

/-! ## Propagation of a permanently blocked column -/

theorem oneApart (g : Greedy a) {t i j : Nat} (x : Z a t i) (y : Z a (t+1) j)
    (diff : i+2 = j ∨ j+2 = i) : False :=
  legal g y t (by omega) i x (.inl ⟨rfl, by unfold gap; omega⟩)

theorem twoApart (g : Greedy a) {t i j : Nat} (x : Z a t i) (y : Z a (t+2) j)
    (diff : i+1 = j ∨ j+1 = i) : False :=
  legal g y t (by omega) i x (.inr ⟨rfl, by unfold gap; omega⟩)

theorem blocked {t d : Nat} (h : ¬ Free a (t+2) (d+1)) :
    Z a t d ∨ Z a t (d+2) ∨ (∃ i, i+1 = d ∧ Z a (t+1) i) ∨ Z a (t+1) (d+3) := by
  apply Classical.byContradiction
  intro no
  apply h
  intro r hr i z atk
  apply no
  rcases atk with ⟨e, di⟩ | ⟨e, di⟩ <;> unfold gap at di
  · have eq : r = t+1 := by omega
    subst r
    by_cases b : i+1 = d
    · exact .inr (.inr (.inl ⟨i, b, z⟩))
    · have eq : i = d+3 := by omega
      subst i
      exact .inr (.inr (.inr z))
  · have eq : r = t := by omega
    subst r
    by_cases b : i = d
    · subst i
      exact .inl z
    · have eq : i = d+2 := by omega
      subst i
      exact .inr (.inl z)

def Guard (a : Nat → Nat) (d : Nat) : Prop :=
  ∃ N, ∀ n, N ≤ n → ∀ i, i+1 = d → ¬ Z a n i

theorem propagate (g : Greedy a) (d : Nat) (guard : Guard a d)
    (dead : Dead a (d+1)) : Dead a (d+5) ∧ Dead a (d+2) ∧ Dead a (d+4) := by
  obtain ⟨L, freeL⟩ := guard
  obtain ⟨K, deny⟩ := dead
  have five : Dead a (d+5) := by
    apply Classical.byContradiction
    intro live
    obtain ⟨n, hn, z, only⟩ := lateSingleton g live (K+L)
    rcases blocked (t := n) (deny (n+2) (by omega)) with h | h | ⟨i, e, h⟩ | h
    · have := only _ h; omega
    · have := only _ h; omega
    · exact freeL _ (by omega) i e h
    · exact oneApart g z h (by omega)
  refine ⟨five, ?_⟩
  obtain ⟨M, deny5⟩ := five
  constructor
  · apply Classical.byContradiction
    intro live
    obtain ⟨n, hn, z, only⟩ := lateSingleton g live (K+L+M+1)
    cases n with
    | zero => omega
    | succ t =>
      have u2 : Z a t (d+2) := by
        rcases blocked (t := t) (deny (t+2) (by omega)) with h | h | ⟨i,e,h⟩ | h
        · exact False.elim (oneApart g h z (by omega))
        · exact h
        · have := only _ h; omega
        · have := only _ h; omega
      have u6 : Z a t (d+6) := by
        rcases blocked (t := t) (d := d+4) (deny5 (t+2) (by omega)) with h | h | ⟨i,e,h⟩ | h
        · exact False.elim (oneApart g h z (by omega))
        · exact h
        · have := only _ h; omega
        · have := only _ h; omega
      rcases blocked (t := t+1) (d := d+4) (deny5 (t+3) (by omega)) with h | h | ⟨i,e,h⟩ | h
      · have := only _ h; omega
      · have := only _ h; omega
      · exact twoApart g u2 h (by omega)
      · exact twoApart g u6 h (by omega)
  · apply Classical.byContradiction
    intro live
    obtain ⟨n, hn, z, only⟩ := lateSingleton g live (K+L+M+1)
    cases n with
    | zero => omega
    | succ t =>
      have u4 : Z a t (d+4) := by
        rcases blocked (t := t) (d := d+4) (deny5 (t+2) (by omega)) with h | h | ⟨i,e,h⟩ | h
        · exact h
        · exact False.elim (oneApart g h z (by omega))
        · have := only _ h; omega
        · have := only _ h; omega
      rcases blocked (t := t+1) (deny (t+3) (by omega)) with h | h | ⟨i,e,h⟩ | h
      · have := only _ h; omega
      · have := only _ h; omega
      · exact freeL _ (by omega) i e h
      · exact twoApart g u4 h (by omega)

theorem deadColumns (g : Greedy a) (h : Dead a 1) :
    Dead a 2 ∧ Dead a 4 ∧ Dead a 5 ∧ Dead a 7 ∧ Dead a 8 := by
  obtain ⟨h5, h2, h4⟩ := propagate g 0 ⟨0, fun _ _ i e => by omega⟩ h
  have guard : Guard a 3 := by
    obtain ⟨T, ht⟩ := h2
    refine ⟨T, ?_⟩
    intro t hT i hi z
    have e : i = 2 := by omega
    subst i
    exact ht _ hT (legal g z)
  obtain ⟨h8, _, h7⟩ := propagate g 3 guard h4
  exact ⟨h2, h4, h5, h7, h8⟩

/-! ## The forced successor, in the nine lowest bits -/

def Mark (v : Nat) : Prop := v % 512 = 447 ∨ v % 512 = 510 ∨ v % 512 = 511

theorem bitFormula {i x : Nat} :
    x.testBit i = decide (x / 2^i % 2 = 1) := by
  have h := Nat.testBit_add x 0 i
  rw [Nat.zero_add, Nat.testBit_zero] at h
  exact h

theorem markBits {v : Nat} (h : Mark v) :
    ¬ ZeroBit v 3 ∧ (¬ ZeroBit v 0 ∨ ¬ ZeroBit v 6) := by
  unfold Mark at h
  simp only [ZeroBit, bitFormula, Nat.reducePow, decide_eq_false_iff_not]
  omega

theorem octal666 {v : Nat} (hv : 1024 ≤ v)
    (b0 : ZeroBit v 0) (b1 : ¬ ZeroBit v 1) (b2 : ¬ ZeroBit v 2)
    (b3 : ZeroBit v 3) (b4 : ¬ ZeroBit v 4) (b5 : ¬ ZeroBit v 5)
    (b6 : ZeroBit v 6) (b7 : ¬ ZeroBit v 7) (b8 : ¬ ZeroBit v 8) :
    v % 512 = 438 := by
  have lg : 10 ≤ v.log2 := (Nat.le_log2 (by omega)).2 hv
  simp only [ZeroBit, bitFormula, Nat.reducePow, decide_eq_false_iff_not] at *
  omega

theorem forced (g : Greedy a) (dead : Dead a 1) :
    ∃ T, ∀ n, T ≤ n → Mark (a n) →
      1024 ≤ a (n+1) ∧ a (n+1) % 512 = 438 := by
  obtain ⟨d2, d4, d5, d7, d8⟩ := deadColumns g dead
  obtain ⟨t1, h1⟩ := dead
  obtain ⟨t2, h2⟩ := d2
  obtain ⟨t4, h4⟩ := d4
  obtain ⟨t5, h5⟩ := d5
  obtain ⟨t7, h7⟩ := d7
  obtain ⟨t8, h8⟩ := d8
  obtain ⟨B, big⟩ := lateLarge g 1024
  refine ⟨t1+t2+t4+t5+t7+t8+B, ?_⟩
  intro n hn hm
  obtain ⟨m3, m06⟩ := markBits hm
  have c1 : ¬ Z a (n+1) 1 := fun z => h1 _ (by omega) (legal g z)
  have c2 : ¬ Z a (n+1) 2 := fun z => h2 _ (by omega) (legal g z)
  have c4 : ¬ Z a (n+1) 4 := fun z => h4 _ (by omega) (legal g z)
  have c5 : ¬ Z a (n+1) 5 := fun z => h5 _ (by omega) (legal g z)
  have c7 : ¬ Z a (n+1) 7 := fun z => h7 _ (by omega) (legal g z)
  have c8 : ¬ Z a (n+1) 8 := fun z => h8 _ (by omega) (legal g z)
  have c0 : Z a (n+1) 0 := by
    rcases blocked (d := 1) (h2 (n+2) (by omega)) with z | z | ⟨i,e,z⟩ | z
    · exact False.elim (h1 _ (by omega) (legal g z))
    · exact False.elim (m3 z)
    · have eq : i = 0 := by omega
      subst i
      exact z
    · exact False.elim (c4 z)
  have c6 : Z a (n+1) 6 := by
    rcases blocked (d := 3) (h4 (n+2) (by omega)) with z | z | ⟨i,e,z⟩ | z
    · exact False.elim (m3 z)
    · exact False.elim (h5 _ (by omega) (legal g z))
    · have eq : i = 2 := by omega
      subst i
      exact False.elim (c2 z)
    · exact z
  have c3 : Z a (n+1) 3 := by
    rcases m06 with m0 | m6
    · rcases blocked (d := 0) (h1 (n+2) (by omega)) with z | z | ⟨i,e,z⟩ | z
      · exact False.elim (m0 z)
      · exact False.elim (h2 _ (by omega) (legal g z))
      · omega
      · exact z
    · rcases blocked (d := 4) (h5 (n+2) (by omega)) with z | z | ⟨i,e,z⟩ | z
      · exact False.elim (h4 _ (by omega) (legal g z))
      · exact False.elim (m6 z)
      · have eq : i = 3 := by omega
        subst i
        exact z
      · exact False.elim (c7 z)
  have large := big (n+1) (by omega)
  exact ⟨large, octal666 large c0 c1 c2 c3 c4 c5 c6 c7 c8⟩

/-! ## Deleting the bit just below the leading one

Inserting the deleted bit b reconstructs the original high prefix.
Only the three marked endings are needed, out of the eight in the paper.
-/

def child (p b : Nat) : Nat :=
  if b = 0 then p + 2^p.log2 else p + 2^p.log2 * 2

def Parent (h p b : Nat) : Prop :=
  b < 2 ∧ 0 < p ∧ p < h ∧ h = child p b ∧
  ∀ j, j ≤ p.log2 → p.testBit j = false → h.testBit j = false

theorem makeParent {k h u b : Nat} (hu : u < 2^k) (hb : b < 2)
    (hh : h = (if b = 0 then 2^k * 2 else 2^k * 3) + u) :
    Parent h (2^k + u) b := by
  have pos := Nat.two_pow_pos k
  have lg : (2^k + u : Nat).log2 = k := by
    have low : k ≤ (2^k + u : Nat).log2 := (Nat.le_log2 (by omega)).2 (by omega)
    have high : (2^k + u : Nat).log2 < k+1 :=
      (Nat.log2_lt (by omega)).2 (by rw [Nat.pow_succ]; omega)
    omega
  refine ⟨hb, by omega, ?_, ?_, ?_⟩
  · split at hh <;> omega
  · unfold child
    rw [lg]
    by_cases e : b = 0 <;> simp [e] at hh ⊢ <;> omega
  · intro j hj bit
    rw [lg] at hj
    by_cases hjk : j = k
    · subst j
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hu] at bit
      contradiction
    · rw [Nat.testBit_two_pow_add_gt (by omega)] at bit
      have form : h = 2^k * (if b = 0 then 2 else 3) + u := by
        by_cases e : b = 0 <;> simp [e] at hh ⊢ <;> exact hh
      rw [form, Nat.testBit_two_pow_mul_add _ hu, if_pos (by omega)]
      exact bit

theorem findParent (h : Nat) (hh : 2 ≤ h) : ∃ p b, Parent h p b := by
  have low : 1 ≤ h.log2 := (Nat.le_log2 (by omega)).2 hh
  let k := h.log2 - 1
  have ek : h.log2 = k + 1 := by unfold k; omega
  have l := Nat.log2_self_le (n := h) (by omega)
  have r := Nat.lt_log2_self (n := h)
  rw [ek, Nat.pow_succ] at l
  rw [ek, Nat.pow_succ, Nat.pow_succ] at r
  by_cases e : h < 2^k * 3
  · exact ⟨_, 0, makeParent (k := k) (u := h - 2^k * 2)
      (by omega) (by decide) (by simp; omega)⟩
  · exact ⟨_, 1, makeParent (k := k) (u := h - 2^k * 3)
      (by omega) (by decide) (by simp; omega)⟩

def ending (d : Nat) : Nat := if d = 0 then 447 else if d = 1 then 510 else 511

theorem ending_cases (d : Nat) : ending d = 447 ∨ ending d = 510 ∨ ending d = 511 := by
  unfold ending
  split
  · exact .inl rfl
  · split <;> simp

theorem ending_inj {d e : Nat} (hd : d < 3) (he : e < 3)
    (eq : ending d = ending e) : d = e := by
  unfold ending at eq
  split at eq <;> split at eq <;> try omega
  all_goals split at eq <;> try omega
  all_goals split at eq <;> omega

theorem lowBits {i : Nat} (d : Nat) (hi : i < 9)
    (h : (ending d).testBit i = false) : (438 : Nat).testBit i = false := by
  have eqs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 :=
    by omega
  rcases ending_cases d with e | e | e <;> rw [e] at h <;>
    rcases eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | exact False.elim ((by decide : ¬ _) h)

theorem noNewZeros {h p b : Nat} (par : Parent h p b) (d i : Nat)
    (hz : ZeroBit (512*p + ending d) i) : ZeroBit (512*h + 438) i := by
  obtain ⟨_, hp, lt, _, high⟩ := par
  have casesD := ending_cases d
  have bound : ending d < 2^9 := by omega
  have pos : 512*p + ending d ≠ 0 := by omega
  obtain ⟨hi, bit⟩ := hz
  constructor
  · apply (Nat.le_log2 (by omega)).2
    have := (Nat.le_log2 pos).1 hi
    omega
  · change (2^9 * h + 438).testBit i = false
    change (2^9 * p + ending d).testBit i = false at bit
    rw [Nat.testBit_two_pow_mul_add _ bound] at bit
    rw [Nat.testBit_two_pow_mul_add _ (by decide : 438 < 2^9)]
    by_cases small : i < 9
    · rw [if_pos small] at bit ⊢
      exact lowBits d small bit
    · rw [if_neg small] at bit ⊢
      have lg : (512*p + ending d).log2 < p.log2 + 1 + 9 := by
        apply (Nat.log2_lt pos).2
        rw [Nat.pow_add]
        have := Nat.lt_log2_self (n := p)
        omega
      exact high _ (by omega) bit

/-- At a 666 successor, the three marked parent words have already occurred. -/
theorem parentRows {a : Nat → Nat} (g : Greedy a) {n : Nat}
    (big : 1024 ≤ a (n+1)) (res : a (n+1) % 512 = 438) :
    ∃ p b, b < 2 ∧ a (n+1) = 512 * child p b + 438 ∧
      ∀ d, ∃ r, r < n+1 ∧ a r = 512*p + ending d := by
  let h := a (n+1) / 512
  have eq : a (n+1) = 512*h + 438 := by unfold h; omega
  obtain ⟨p, b, par⟩ := findParent h (by omega)
  refine ⟨p, b, par.1, ?_, ?_⟩
  · rw [← par.2.2.2.1]
    exact eq
  · intro d
    have hp := par.2.2.1
    have ed := ending_cases d
    apply earlier g (n := n+1) (v := 512*p + ending d) (by omega)
    intro i hi
    apply legal g
    unfold Z
    rw [eq]
    exact noNewZeros par d i hi

/-! ## Counting without any external combinatorics library -/

open Classical in
noncomputable def count (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => count P n + if P n then 1 else 0

theorem count_mono {P : Nat → Prop} {m n : Nat} (h : m ≤ n) : count P m ≤ count P n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact Nat.le_refl _
  | succ n ih =>
    by_cases b : m = n+1
    · rw [b]; exact Nat.le_refl _
    · have := ih (by omega)
      rw [count]
      omega

theorem count_grows (P : Nat → Prop) (often : ∀ T, ∃ t, T ≤ t ∧ P t) (B : Nat) :
    ∃ n, B ≤ count P n := by
  induction B with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨t, ht, hp⟩ := often n
    have := count_mono (P := P) ht
    refine ⟨t+1, ?_⟩
    rw [count, if_pos hp]
    omega

theorem count_drop (P : Nat → Prop) (T N : Nat) :
    count P N ≤ count (fun i => T ≤ i ∧ P i) N + T := by
  induction N with
  | zero => simp [count]
  | succ N ih =>
    by_cases e : T ≤ N
    · rw [count, count]
      by_cases h : P N <;> simp [e, h] <;> omega
    · have cap : ∀ n, count P n ≤ n := by
        intro n
        induction n with
        | zero => simp [count]
        | succ k ih =>
          rw [count]
          split <;> omega
      have := cap (N+1)
      omega

theorem erase_one (Q : Nat → Prop) (j N : Nat) (hj : Q j) :
    count (fun k => Q k ∧ k ≠ j) N + (if j < N then 1 else 0) = count Q N := by
  induction N with
  | zero => simp [count]
  | succ N ih =>
    rw [count, count]
    by_cases e : N = j
    · subst N
      simp [hj] at ih ⊢
      omega
    · by_cases h : Q N <;> simp [e, h] at ih ⊢ <;> split at ih <;> split <;> omega

/-- A relation covering every source point with disjoint nonempty fibres. -/
theorem count_le (P Q : Nat → Prop) (R : Nat → Nat → Prop) (M N : Nat)
    (existsTarget : ∀ i, i < M → P i → ∃ j, j < N ∧ Q j ∧ R i j)
    (recover : ∀ i i' j, R i j → R i' j → i = i') : count P M ≤ count Q N := by
  induction M generalizing Q with
  | zero => simp [count]
  | succ m ih =>
    rw [count]
    by_cases hm : P m
    · rw [if_pos hm]
      obtain ⟨j, hj, hq, hr⟩ := existsTarget m (by omega) hm
      have small := ih (fun k => Q k ∧ k ≠ j) (by
        intro i hi hp
        obtain ⟨k, hk, hqk, hrk⟩ := existsTarget i (by omega) hp
        refine ⟨k, hk, ⟨hqk, ?_⟩, hrk⟩
        intro eq
        subst k
        have := recover i m j hrk hr
        omega)
      have del := erase_one Q j N hq
      rw [if_pos hj] at del
      omega
    · rw [if_neg hm, Nat.add_zero]
      exact ih Q (fun i hi hp => existsTarget i (by omega) hp)

theorem twice (P : Nat → Prop) (N : Nat) :
    count (fun i => P (i/2)) (2*N) = 2 * count P N := by
  induction N with
  | zero => simp [count]
  | succ N ih =>
    rw [Nat.mul_succ, count, count, ih, count]
    have a : (2*N+1)/2 = N := by omega
    have b : 2*N/2 = N := by omega
    by_cases e : P N <;> simp [a, b, e] <;> omega

theorem thrice (P : Nat → Prop) (N : Nat) :
    count (fun i => P (i/3)) (3*N) = 3 * count P N := by
  induction N with
  | zero => simp [count]
  | succ N ih =>
    rw [Nat.mul_succ, count, count, count, ih, count]
    have a : (3*N+2)/3 = N := by omega
    have b : (3*N+1)/3 = N := by omega
    have c : 3*N/3 = N := by omega
    by_cases e : P N <;> simp [a, b, c, e] <;> omega

/-! ## An injection from three copies of the late marks to two copies of all marks

Index 3*n+d chooses one of three parent endings. Index 2*r+b records
the earlier row r and the bit deleted from the high prefix of row n+1.
The image uniquely determines n because the greedy sequence is injective.
-/

def Link (a : Nat → Nat) (i j : Nat) : Prop :=
  ∃ p, a (j/2) = 512*p + ending (i%3) ∧
       a (i/3+1) = 512 * child p (j%2) + 438

theorem recover (g : Greedy a) (i i' j : Nat) (h : Link a i j) (h' : Link a i' j) :
    i = i' := by
  obtain ⟨p, eq, succ⟩ := h
  obtain ⟨q, eq', succ'⟩ := h'
  have e1 := ending_cases (i%3)
  have e2 := ending_cases (i'%3)
  have same : p = q := by omega
  subst q
  have digit := ending_inj (d := i%3) (e := i'%3) (by omega) (by omega) (by omega)
  have := distinct g (succ.trans succ'.symm)
  omega

theorem unboundedMarks (g : Greedy a) (T : Nat) :
    ∃ t, T ≤ t ∧ Mark (a t) := by
  obtain ⟨b, hb⟩ := finiteBound a T
  let w := b + 10
  have high := Nat.lt_two_pow_self (n := w)
  have wbig : b + 10 ≤ w := Nat.le_refl _
  have div : 512 ∣ 2^w := Nat.pow_dvd_pow 2 (show 9 ≤ w by omega)
  have rem := Nat.mod_eq_zero_of_dvd div
  obtain ⟨t, ht⟩ := allOnes g w (by omega)
  refine ⟨t, ?_, .inr (.inr ?_)⟩
  · by_cases s : t < T
    · have := hb t s
      omega
    · omega
  · omega

/-- This conclusion does not assume any column is permanently blocked. -/
theorem exceptions (g : Greedy a) (T : Nat) :
    ∃ n, T ≤ n ∧ Mark (a n) ∧ ¬ (1024 ≤ a (n+1) ∧ a (n+1) % 512 = 438) := by
  apply Classical.byContradiction
  intro bad
  let P := fun n => Mark (a n)
  let L := fun n => T ≤ n ∧ P n
  obtain ⟨N, many⟩ := count_grows P (unboundedMarks g) (3*T+1)
  have cover : ∀ i, i < 3*N → L (i/3) → ∃ j, j < 2*N ∧ P (j/2) ∧ Link a i j := by
    intro i hi hl
    have forcedRow : 1024 ≤ a (i/3+1) ∧ a (i/3+1) % 512 = 438 := by
      apply Classical.byContradiction
      intro no
      exact bad ⟨i/3, hl.1, hl.2, no⟩
    obtain ⟨p, b, hb, eq, all⟩ := parentRows g forcedRow.1 forcedRow.2
    obtain ⟨r, hr, er⟩ := all (i%3)
    refine ⟨2*r+b, by omega, ?_, ?_⟩
    · have mark := ending_cases (i%3)
      change Mark (a ((2*r+b)/2))
      rw [show (2*r+b)/2 = r by omega, er]
      unfold Mark
      omega
    · unfold Link
      rw [show (2*r+b)/2 = r by omega, show (2*r+b)%2 = b by omega]
      exact ⟨p, er, eq⟩
  have bound := count_le (fun i => L (i/3)) (fun j => P (j/2)) (Link a)
    (3*N) (2*N) cover (recover g)
  rw [thrice, twice] at bound
  have drop : count P N ≤ count L N + T := count_drop P T N
  omega

theorem column_one_live (g : Greedy a) : ¬ Dead a 1 := by
  intro dead
  obtain ⟨T, tail⟩ := forced g dead
  obtain ⟨n, hn, mark, bad⟩ := exceptions g T
  exact bad (tail n hn mark)

/-- The universal theorem uses just the greedy rule. -/
theorem single_zero (a : Nat → Nat) (g : Greedy a) (r : Nat) (hr : 2 ≤ r) :
    ∃ n, a n = 2^r - 3 :=
  singleOccurs g (column_one_live g) r hr

/-- Closed theorem about the sequence constructed above. -/
theorem shannon_single_zero (r : Nat) (hr : 2 ≤ r) :
    ∃ n, shannon n = 2^r - 3 :=
  single_zero shannon shannon_greedy r hr

/-- Unfolded interface for comparing the hypothesis with the registered problem. -/
theorem from_rule (a : Nat → Nat)
    (least : ∀ n, let ok := fun v =>
      (∀ r < n, a r ≠ v) ∧ ∀ r < n, ∀ i j : Nat,
      (i ≤ (a r).log2 ∧ (a r).testBit i = false) →
      (j ≤ v.log2 ∧ v.testBit j = false) →
      ¬ ((n = r+1 ∧ i-j+(j-i) = 2) ∨ (n = r+2 ∧ i-j+(j-i) = 1))
      ok (a n) ∧ ∀ v, ok v → a n ≤ v)
    (r : Nat) (hr : 2 ≤ r) : ∃ n, a n = 2^r - 3 :=
  single_zero a least r hr

end Knight

#print axioms Knight.shannon_greedy
#print axioms Knight.from_rule
#print axioms Knight.unique
#print axioms Knight.exceptions
#print axioms Knight.single_zero
#print axioms Knight.shannon_single_zero

