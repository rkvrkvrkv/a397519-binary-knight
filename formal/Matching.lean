import Parity

/-!
# A finite upper bound for a single orbit on the five-edge channel

The hypotheses describe M codewords of length n. Each coordinate is one
of 00, 01, 02, 10, 20. Both projections identify the message. Each word
uses only symbols of the first word. Every double transposition of that
word (successive swaps, not necessarily disjoint) occurs in the code.
This last property holds for the orbit of a group containing Alt(n).
No assertion about the classification of permutation groups is needed.
-/

namespace Matching

abbrev Letter := Nat × Nat
abbrev Word := Nat → Letter

def allowed (e : Letter) := e.1 ≤ 2 ∧ e.2 ≤ 2 ∧ (e.1 = 0 ∨ e.2 = 0)

def swap (w : Word) (i j k : Nat) : Letter :=
  if k = i then w j else if k = j then w i else w k

structure Code (n M : Nat) (w : Nat → Word) : Prop where
  edges : ∀ i, i < n → allowed (w 0 i)
  shared : ∀ r, r < M → ∀ i, i < n → ∃ j, j < n ∧ w r i = w 0 j
  left : ∀ r s, r < M → s < M → (∀ i, i < n → (w r i).1 = (w s i).1) → r = s
  right : ∀ r s, r < M → s < M → (∀ i, i < n → (w r i).2 = (w s i).2) → r = s
  even : ∀ i j k l, i < n → j < n → k < n → l < n → i ≠ j → k ≠ l →
    ∃ r, r < M ∧ ∀ t, t < n → w r t = swap (swap (w 0) i j) k l t

theorem allCount (n : Nat) : Knight.count (fun _ => True) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Knight.count, if_pos trivial, ih]

theorem sizeBound {m n : Nat} (R : Nat → Nat → Prop)
    (toPoint : ∀ i, i < m → ∃ j, j < n ∧ R i j)
    (fromPoint : ∀ i i' j, R i j → R i' j → i = i') : m ≤ n := by
  have h := Knight.count_le (fun _ => True) (fun _ => True) R m n (by
    intro i hi _
    obtain ⟨j,hj,link⟩ := toPoint i hi
    exact ⟨j,hj,trivial,link⟩) fromPoint
  rwa [allCount, allCount] at h

def serial (p : Letter) : Nat := if p.2 = 0 then p.1 else p.2 + 2

theorem serial_inj {x y : Letter} (hx : allowed x) (hy : allowed y)
    (h : serial x = serial y) : x = y := by
  unfold allowed at hx hy
  unfold serial at h
  apply Prod.ext <;> split at h <;> split at h <;> omega

variable {n M : Nat} {w : Nat → Word}

theorem duplicate (c : Code n M w) (hn : 6 ≤ n) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ w 0 i = w 0 j := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le.mpr hn
  apply sizeBound (n := 5) (m := n) (fun i j => i < n ∧ serial (w 0 i) = j)
  · intro i hi
    refine ⟨_, ?_, hi, rfl⟩
    have := c.edges i hi
    unfold allowed at this
    unfold serial
    split <;> omega
  · intro i j k hi hj
    have same := serial_inj (c.edges i hi.1) (c.edges j hj.1) (hi.2.trans hj.2.symm)
    exact Classical.byContradiction (fun ne => no ⟨i,j,hi.1,hj.1,ne,same⟩)

theorem anySwap (c : Code n M w) (hn : 6 ≤ n) (i j : Nat)
    (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    ∃ r, r < M ∧ ∀ t, t < n → w r t = swap (w 0) i j t := by
  obtain ⟨k,l,hk,hl,d,e⟩ := duplicate c hn
  have fixed : swap (w 0) k l = w 0 := by
    funext t
    unfold swap
    split
    · next eq => rw [eq,e]
    · split
      · next eq => rw [eq,e]
      · rfl
  have := c.even k l i j hk hl hi hj d ne
  rwa [fixed] at this

theorem sameLetter (c : Code n M w) (hn : 6 ≤ n) (hm : 0 < M) (i j : Nat)
    (hi : i < n) (hj : j < n)
    (share : (w 0 i).1 = (w 0 j).1 ∨ (w 0 i).2 = (w 0 j).2) : w 0 i = w 0 j := by
  by_cases ne : i = j
  · rw [ne]
  obtain ⟨r,hr,er⟩ := anySwap c hn i j hi hj ne
  have eq : r = 0 := by
    rcases share with h | h
    · apply c.left _ _ hr hm
      intro t ht
      rw [er t ht]
      unfold swap
      split
      · next e => rw [e,h]
      · split
        · next e => rw [e,h]
        · rfl
    · apply c.right _ _ hr hm
      intro t ht
      rw [er t ht]
      unfold swap
      split
      · next e => rw [e,h]
      · split
        · next e => rw [e,h]
        · rfl
  subst r
  simpa [swap] using er i hi

/-- A codeword is determined by the binary mask of its zero left endpoints. -/
theorem fiveEdgeBound (c : Code n M w) (hn : 6 ≤ n) : M ≤ 2^n := by
  apply sizeBound (fun r b => r < M ∧
    ∀ i, i < n → (b.testBit i = true ↔ (w r i).1 = 0))
  · intro r hr
    obtain ⟨b,hb,bit⟩ := Knight.Parity.mask (fun i => (w r i).1 = 0) n
    refine ⟨b,hb,hr,?_⟩
    intro i hi
    rw [bit]
    simp [hi]
  · rintro r s b ⟨hr,br⟩ ⟨hs,bs⟩
    apply c.left r s hr hs
    intro i hi
    have same := (br i hi).symm.trans (bs i hi)
    obtain ⟨j,hj,ej⟩ := c.shared r hr i hi
    obtain ⟨k,hk,ek⟩ := c.shared s hs i hi
    rw [ej,ek] at same ⊢
    have a := c.edges j hj
    have d := c.edges k hk
    unfold allowed at a d
    have h := sameLetter c hn (by omega) j k hj hk (by omega)
    rw [h]

end Matching

#print axioms Matching.fiveEdgeBound
