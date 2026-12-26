import Std
/- All lists are least significant digit first. The type enforces the alphabet.
   Positive overlap s = l+1 uses h = s+r. No assumption on the interior list. -/
namespace DigitOverlap

inductive Digit where
  | two
  | three
  deriving DecidableEq, Repr
open Digit

abbrev Word := List Digit
def digit : Digit → Nat
  | two => 2
  | three => 3
def val : Word → Nat
  | [] => 0
  | d :: w => digit d + 4 * val w

abbrev run (n : Nat) (d : Digit) := List.replicate n d
def frame (h : Nat) (w : Word) : Word :=
  [three] ++ run h two ++ w ++ run h three

theorem val_append (u v : Word) :
    val (u ++ v) = val u + 4 ^ u.length * val v := by
  induction u with
  | nil => simp [val]
  | cons d u ih =>
    simp only [List.cons_append, List.length_cons, val, ih,
      Nat.pow_succ, Nat.mul_add, Nat.mul_assoc]
    ac_rfl

theorem run_add (i j : Nat) (d : Digit) :
    run (i+j) d = run i d ++ run j d := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [Nat.succ_add]
    simp only [run, List.replicate_succ, List.cons_append] at *
    rw [ih]

theorem threes (n : Nat) : val (run n three) + 1 = 4^n := by
  induction n with
  | zero => simp [run, val]
  | succ n ih =>
    rw [Nat.pow_succ, ← ih]
    change 3 + 4 * val (run n three) + 1 = _
    omega

def low (l : Nat) : Word := three :: run l two

theorem sum_carry (l : Nat) :
    val (run (l+1) three) + val (low l) = val (run (l+1) two) + 4^(l+1) := by
  have v : val (low l) = val (run (l+1) two) + 1 := by
    change 3 + 4 * val (run l two) = 2 + 4 * val (run l two) + 1
    omega
  have t := threes (l+1)
  omega

theorem join_carry (l : Nat) (w : Word) :
    val (run (l+1) two ++ (three :: w)) =
      val (run (l+1) three) + val (low l ++ (two :: w)) := by
  rw [val_append, val_append]
  have len : (low l).length = l+1 := by simp [low,run]
  rw [len, List.length_replicate]
  simp only [val, digit, Nat.mul_add]
  have s := sum_carry l
  omega

def front (l : Nat) (i : Word) := low l ++ (two :: i)
def input (l : Nat) (i : Word) := front l i ++ run (l+1) three
def output (l : Nat) (i : Word) :=
  front l i ++ (run (l+1) two ++ (three :: (i ++ run (l+1) three)))

theorem overlap_value (l : Nat) (i : Word) :
    val (output l i) = (1 + 4 ^ (front l i).length) * val (input l i) := by
  unfold output
  rw [val_append, join_carry, Nat.mul_add, ← Nat.add_assoc]
  have ell : low l ++ (two :: (i ++ run (l+1) three)) = input l i := by
    simp [input, front, List.append_assoc]
  rw [ell, Nat.add_mul, Nat.one_mul]
  exact congrArg (· + 4^(front l i).length * val (input l i))
    (val_append (front l i) (run (l+1) three)).symm

def inside (r : Nat) (w : Word) := run r two ++ w ++ run r three
def copied (l r : Nat) (w : Word) :=
  w ++ run r three ++ run (l+1) two ++ [three] ++ run r two ++ w

theorem input_frame (l r : Nat) (w : Word) :
    input l (inside r w) = frame (l+1+r) w := by
  have ta : run (l+1+r) two = run l two ++ [two] ++ run r two := by
    rw [run_add, run_add l 1 two]
    rfl
  have tb : run (l+1+r) three = run r three ++ run (l+1) three := by
    rw [Nat.add_comm (l+1), run_add]
  simp [input, front, low, inside, frame, ta, tb, List.append_assoc]

theorem output_frame (l r : Nat) (w : Word) :
    output l (inside r w) = frame (l+1+r) (copied l r w) := by
  have ta : run (l+1+r) two = run l two ++ [two] ++ run r two := by
    rw [run_add, run_add l 1 two]
    rfl
  have tb : run (l+1+r) three = run r three ++ run (l+1) three := by
    rw [Nat.add_comm (l+1), run_add]
  simp [output, front, low, inside, copied, frame, ta, tb, List.append_assoc]

theorem positive_overlap (l r : Nat) (w : Word) :
    let x := frame (l+1+r) w
    let y := frame (l+1+r) (copied l r w)
    let d := x.length - (l+1)
    val y = (1+4^d)*val x ∧ y.length = x.length+d := by
  dsimp only
  rw [← output_frame, ← input_frame]
  have len : (input l (inside r w)).length - (l+1) = (front l (inside r w)).length := by
    simp [input,run]
  rw [len]
  refine ⟨overlap_value l (inside r w), ?_⟩
  simp [output, input, front, low, run]
  <;> omega

theorem zero_overlap (x : Word) :
    val (x++x) = (1+4^x.length)*val x ∧ (x++x).length = x.length+x.length := by
  rw [val_append, Nat.add_mul, Nat.one_mul, List.length_append]
  exact ⟨rfl,rfl⟩

def twos : Word → Nat
  | [] => 0
  | two :: w => 1 + twos w
  | three :: w => twos w

theorem twos_append (u v : Word) :
    twos (u ++ v) = twos u + twos v := by
  induction u with
  | nil => simp [twos]
  | cons d u ih =>
    cases d <;> simp [twos, ih, Nat.add_assoc]

theorem twos_run (n : Nat) :
    twos (run n two) = n ∧ twos (run n three) = 0 := by
  induction n with
  | zero => simp [twos, run]
  | succ n ih =>
    change 1 + twos (run n two) = n+1 ∧ twos (run n three) = 0
    omega

/-- Every legal overlap in the frame construction preserves both ends,
    has the required integer value, and doubles the number of digits 2.
    The middle begins and ends with the original middle, when nonempty. -/
theorem arbitrary_overlap (h s : Nat) (w : Word) (hs : s ≤ h) :
    let x := frame h w
    let d := x.length - s
    ∃ middle : Word,
      let y := frame h (w ++ middle ++ w)
      val y = (1+4^d)*val x ∧ y.length = x.length + d ∧ twos y = 2*twos x := by
  dsimp only
  cases s with
  | zero =>
    refine ⟨run h three ++ [three] ++ run h two, ?_⟩
    have hu : frame h (w ++ (run h three ++ [three] ++ run h two) ++ w) =
        frame h w ++ frame h w := by simp [frame,List.append_assoc]
    rw [hu, Nat.sub_zero]
    obtain ⟨a,b⟩ := zero_overlap (frame h w)
    exact ⟨a,b,by rw [twos_append,Nat.two_mul]⟩
  | succ l =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hs
    refine ⟨run r three ++ run (l+1) two ++ [three] ++ run r two, ?_⟩
    have hv : w ++ (run r three ++ run (l+1) two ++ [three] ++ run r two) ++ w =
        copied l r w := by simp [copied, List.append_assoc]
    rw [hv]
    obtain ⟨a,b⟩ := positive_overlap l r w
    refine ⟨a,b,?_⟩
    simp only [frame, copied, twos_append, twos, (twos_run _).1, (twos_run _).2]
    omega

#print axioms positive_overlap
#print axioms zero_overlap
#print axioms arbitrary_overlap
end DigitOverlap

/- Uniqueness of a sorted list of positive exponents, allowing each
   factor (1+4^d) to occur with multiplicity 1, 2, or 3. -/
namespace DigitOverlap

abbrev Levels := List (Nat × Nat)

def weight : Levels → Nat
  | [] => 1
  | (d,c)::t => (1+4^d)^c * weight t

def sorted : Levels → Prop
  | [] => True
  | (d,c)::t => 0 < d ∧ 0 < c ∧ c ≤ 3 ∧ (∀ p ∈ t, d < p.1) ∧ sorted t

theorem pow_res (d c : Nat) (hd : d > 0) :
    (1+4^d)^c % 4^(d+1) = (1+c*4^d) % 4^(d+1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have e : (1+c*4^d)*(1+4^d) = (1+(c+1)*4^d) + c*4^(d+d) := by
      simp only [Nat.pow_add, Nat.add_mul, Nat.mul_add,
        Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
      ac_rfl
    have div : 4^(d+1) ∣ c*4^(d+d) :=
      Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 4 (show d+1 ≤ d+d by omega)) c
    rw [Nat.pow_succ (1+4^d), Nat.mul_mod, ih, ← Nat.mul_mod, e,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.add_zero, Nat.mod_mod]

theorem modulus_bound (d : Nat) : 1 < 4^(d+1) := by
  have z : 0 < 4^d := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  omega

theorem tail_res (t : Levels) (d : Nat) (h : ∀ p ∈ t, d < p.1) :
    weight t % 4^(d+1) = 1 := by
  have a := Nat.mod_eq_of_lt (modulus_bound d)
  induction t with
  | nil => exact a
  | cons p t ih =>
    rcases p with ⟨e,c⟩
    have he : d+1 ≤ e := h (e,c) (List.mem_cons_self)
    have h1 : (1+4^e)%4^(d+1)=1 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 4 he), Nat.add_zero, Nat.mod_mod, a]
    have h2 : (1+4^e)^c%4^(d+1)=1 := by
      clear h
      induction c with
      | zero => exact a
      | succ c ic =>
        rw [Nat.pow_succ (1+4^e), Nat.mul_mod, h1, ic, Nat.one_mul, a]
    have h3 : ∀ p ∈ t, d < p.1 := fun p hp => h p (List.mem_cons_of_mem _ hp)
    rw [weight, Nat.mul_mod, h2, ih h3, Nat.one_mul, a]

theorem head_res (d c : Nat) (t : Levels) (h : sorted ((d,c)::t)) :
    weight ((d,c)::t) % 4^(d+1) = 1+c*4^d := by
  obtain ⟨hd,hc,hc3,ht,_⟩ := h
  have h4 : 4 ≤ 4^d := Nat.pow_le_pow_right (by decide : 4 > 0) (show 1 ≤ d by omega)
  have hc' : c*4^d ≤ 3*4^d := Nat.mul_le_mul_right _ hc3
  have u : 1+c*4^d < 4^(d+1) := by rw [Nat.pow_succ]; omega
  rw [weight,Nat.mul_mod,tail_res t d ht,Nat.mul_one,Nat.mod_mod,
      pow_res d c hd,Nat.mod_eq_of_lt u]

theorem not_equal (d c : Nat) (t s : Levels) (h : sorted ((d,c)::t))
    (hs : ∀ p ∈ s, d < p.1) : weight ((d,c)::t) ≠ weight s := by
  intro e
  have u := head_res d c t h
  rw [e,tail_res s d hs] at u
  have hc : 0 < c := h.2.1
  have v := Nat.mul_pos hc (Nat.pow_pos (n:=d) (by decide : 0 < 4))
  omega

theorem distinct_levels (s t : Levels) (hs : sorted s) (ht : sorted t)
    (e : weight s = weight t) : s=t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons p t =>
      rcases p with ⟨f,g⟩
      exact False.elim (not_equal f g t [] ht (by simp) e.symm)
  | cons p s ih =>
    rcases p with ⟨a,b⟩
    cases t with
    | nil => exact False.elim (not_equal a b s [] hs (by simp) e)
    | cons p t =>
      rcases p with ⟨c,d⟩
      rcases Nat.lt_trichotomy a c with h|h|h
      · apply False.elim
        apply not_equal a b s ((c,d)::t) hs _ e
        intro p hp
        rcases List.mem_cons.mp hp with he|he
        · rw [he]; exact h
        exact Nat.lt_trans h (ht.2.2.2.1 p he)
      · subst c
        have u := head_res a b s hs
        rw [e,head_res a d t ht] at u
        have hb : d = b := Nat.mul_right_cancel (Nat.pow_pos (by decide : 0 < 4))
           (Nat.add_left_cancel u)
        subst d
        rw [weight,weight] at e
        have pow : 0 < (1+4^a)^b := Nat.pow_pos (Nat.add_pos_left (by decide : 0 < 1) _)
        have es := ih t hs.2.2.2.2 ht.2.2.2.2 (Nat.mul_left_cancel pow e)
        rw [es]
      · apply False.elim
        apply not_equal c d t ((a,b)::s) ht _ e.symm
        intro p hp
        rcases List.mem_cons.mp hp with he|he
        · rw [he]; exact h
        exact Nat.lt_trans h (hs.2.2.2.1 p he)

#print axioms distinct_levels
end DigitOverlap
