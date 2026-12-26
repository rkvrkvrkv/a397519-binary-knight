import Std
/- A kernel-checked certificate for the eighteen games of README.md.
   Numbers 0..9 index rows. Columns are ten-bit masks. No native_decide. -/
namespace Ribbon

abbrev Board := List Nat
def initial (k l : Nat) : Board :=
  [37,9 + (1 <<< l)] ++
  (if k <= 2 then [14,146,[148,276,644].getD k 0]
   else if k == 8 then [138,14] else
   [if k <= 4 then 26 else 138,22,[28,140,152,392,280].getD (k-3) 0])

def bit (b : Board) (c i : Nat) := (b.getD c 0).testBit i

def row (b : Board) (i : Nat) :=
  b.foldl (fun w x => w*2 + if x.testBit i then 1 else 0) 0

def leading (b : Board) :=
  [5,6,0,1].foldl (fun w i => w*32 + row b i) 0

def tailRow (i : Nat) := 2 <= i && i < 10 && i != 5 && i != 6

def increase (k l : Nat) (b : Board) (i j : Nat) : Bool :=
  let old := leading (initial k l)
  let new := leading b
  let xy := 16 * row (b.take 4) i + row (b.take 4) j
  let ref := if k <= 2 then 16*10+6 else 16*11+4
  (new > old) || (new == old && i != j && tailRow i && tailRow j &&
    (xy > ref || (xy == ref && k <= 2 && bit b 4 i && bit b 4 j)))

def finish (k l : Nat) (b : Board) (h f : Nat) : Bool :=
  let n := if k == 8 then 4 else 5
  let orig := initial k l
  let isSquare := (List.range n).all fun j =>
    ((b.getD j 0 >>> n) == (orig.getD j 0 >>> n)) &&
    (List.range n).all fun i => bit b j i == bit b i j
  let boundary := bit b 0 0 || (2 <= k && k < 8 && bit b 0 1 &&
    2 <= h && h < n && 1 <= f && f < n && bit b 0 h && bit b 1 f &&
    (f == 1 || f == h || bit b f f || bit b f h))
  b.length == n && isSquare && boundary

def done (k l : Nat) (b : Board) (i j : Nat) : Bool :=
  increase k l b i j || finish k l b i j

def alone (c d : Nat) := (List.range 10).filter (fun i => c.testBit i && !d.testBit i)
def switch (c d : Nat) (b : Board) (x y : Nat) : Board :=
  let z := (1 <<< x) + (1 <<< y)
  (c ^^^ z) :: (d ^^^ z) :: b

def injects (f : Nat → Nat) (X Y : List Nat) : Prop :=
  (∀ x ∈ X, f x ∈ Y) ∧ (∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y)

theorem injection_count {f : Nat → Nat} {X Y : List Nat}
    (nd : X.Nodup) (h : injects f X Y) : X.length ≤ Y.length := by
  induction X generalizing Y with
  | nil => simp
  | cons a t ih =>
    obtain ⟨neg,nt⟩ := List.nodup_cons.mp nd
    have mem : f a ∈ Y := h.1 a (by simp)
    have h' : injects f t (Y.erase (f a)) := by
      constructor
      · intro x hx
        have ne : f x ≠ f a := by
          intro eq
          have xa := h.2 x (by simp [hx]) a (by simp) eq
          exact neg (xa ▸ hx)
        exact (List.mem_erase_of_ne ne).mpr (h.1 x (by simp [hx]))
      · exact fun x hx y hy => h.2 x (by simp [hx]) y (by simp [hy])
    have m := ih nt h'
    rw [List.length_erase_of_mem mem] at m
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

/-- A losing family would be closed under reordering, avoid every
terminal, and have a pairing all of whose single flips stay in it. -/
structure Closed (k l : Nat) (R : Board → Prop) : Prop where
  rename : ∀ b c, R b → b.Perm c → R c
  avoid : ∀ b i j, R b → done k l b i j = false
  respond : ∀ c d b, R (c :: d :: b) →
      ∃ f, injects f (alone c d) (alone d c) ∧
        ∀ x ∈ alone c d, R (switch c d b x (f x))

def Win (k l : Nat) (b : Board) := ∀ R, Closed k l R → ¬ R b

theorem endgame {k l} {b : Board} (i j : Nat)
    (test : done k l b i j = true) : Win k l b := by
  intro R closed hr
  have contra := closed.avoid b i j hr
  simp [test] at contra

theorem moveCols {k l} {b : Board} (c : Board) (p : b.Perm c) (ok : Win k l c) :
    Win k l b := by
  intro R closed hr
  exact ok R closed (closed.rename b c hr p)

theorem rectangle {k l c d b} (A B : List Nat)
    (nd : A.Nodup) (inc : A.all (fun i => (alone c d).contains i) = true)
    (size : ((alone d c).filter (fun i => !B.contains i)).length < A.length)
    (win : ∀ x ∈ A, ∀ y ∈ B, Win k l (switch c d b x y)) :
    Win k l (c :: d :: b) := by
  intro R closed hr
  obtain ⟨f,inj,stays⟩ := closed.respond c d b hr
  have hab : ∀ i ∈ A, i ∈ alone c d := by
    intro i hi
    have := List.all_eq_true.mp inc i hi
    simpa using this
  apply Nat.not_le_of_lt size
  apply injection_count (f:=f) nd
  constructor
  · intro x hx
    have out : f x ∉ B := by
      intro hy
      exact win x hx (f x) hy R closed (stays x (hab x hx))
    exact List.mem_filter.mpr ⟨inj.1 x (hab x hx), by simp [out]⟩
  · exact fun x hx y hy => inj.2 x (hab x hx) y (hab y hy)

end Ribbon
