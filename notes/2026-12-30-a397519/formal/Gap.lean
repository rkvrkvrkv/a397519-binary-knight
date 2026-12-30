import Init
namespace Band
structure Hole where
  left : Nat
  n : Nat
  deriving Repr, DecidableEq
def score (n : Nat) := if n < 4 then 0 else 2^(n-4)
def touches (h : Hole) (a : Nat) : Prop := a = h.left+3 ∨ a+3 = h.left+2*h.n
instance (h : Hole) (a : Nat) : Decidable (touches h a) := by unfold touches; infer_instance
def step (h : Hole) (a : Nat) : Nat :=
  if h.n ≤ 2 then 0 else if touches h a then (if h.n=3 then 4 else h.n) else h.n-1
def sumBy {α : Type} (l : List α) (f : α → Nat) := (l.map f).sum
def mass (gs : List Hole) := sumBy gs (fun h => score h.n)
def after (gs : List Hole) (a : Nat) := sumBy gs (fun h => score (step h a))
def load (gs : List Hole) (a : Nat) := sumBy gs (fun h => if touches h a then score h.n else 0)
def births (gs : List Hole) (a : Nat) := sumBy gs (fun h => if h.n=3 ∧ a=h.left+3 then 1 else 0)
def capacity (gs : List Hole) := sumBy gs (fun h => h.n-3)
theorem dbl (n : Nat) (hn : 5 ≤ n) : score n = score (n-1)*2 := by
  unfold score
  rw [if_neg (by omega : ¬ n < 4), if_neg (by omega : ¬ n-1 < 4),
    show n - 4 = n - 1 - 4 + 1 by omega, Nat.pow_succ]
theorem bound (n : Nat) : n-3 ≤ score n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases sm : n < 3
    · omega
    by_cases he : n=3
    · subst n; decide
    rw [dbl _ (by omega), Nat.add_sub_cancel]
    omega
theorem cap (gs : List Hole) : capacity gs ≤ mass gs := by
  induction gs with
  | nil => simp [capacity,mass,sumBy]
  | cons h t ih =>
    have b := bound h.n
    simp [capacity,mass,sumBy] at ih ⊢
    omega
theorem half (h : Hole) (a : Nat) : 2*score (step h a) ≤ score h.n +
    (if touches h a then score h.n else 0) +2*(if h.n=3 ∧ a=h.left+3 then 1 else 0) := by
  by_cases sm : h.n ≤ 2
  · simp [step,sm,score]
  by_cases three : h.n=3
  · by_cases hit : touches h a
    · have eq : a=h.left+3 := by unfold touches at hit; omega
      simp [step,three,eq,score,touches]
    · simp [step,hit,three,score]
  by_cases hit : touches h a
  · simp [step,sm,hit,three]; omega
  by_cases eq : h.n=4
  · simp [step,hit,eq,score]
  simp [step,sm,hit,three,dbl h.n (by omega)]
  omega
theorem agg (gs : List Hole) (a : Nat) : 2*after gs a ≤ mass gs + load gs a + 2*births gs a := by
  induction gs with
  | nil => simp [after,mass,load,births,sumBy]
  | cons h t ih =>
    have b := half h a
    simp [after,mass,load,births,sumBy] at ih ⊢
    omega
theorem point {α : Type} (l : List α) (h : l.Nodup) (P : α → Prop) [DecidablePred P]
    (uniq : ∀ x y, P x → P y → x = y) (m : Nat) :
    sumBy l (fun x => if P x then m else 0) ≤ m := by
  have aux : ∀ ys : List α, (∀ y ∈ ys, ¬ P y) →
      sumBy ys (fun x => if P x then m else 0) = 0 := by
    intro ys
    induction ys with
    | nil => simp [sumBy]
    | cons y ys ih =>
      intro e
      have z := ih (fun q hq => e q (by simp [hq]))
      simp [sumBy,e y (by simp)] at z ⊢
      exact z
  induction l with
  | nil => simp [sumBy]
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    by_cases hp : P x
    · have z := aux t (fun y hy py => hx ((uniq y x py hp) ▸ hy))
      simp [sumBy,hp] at z ⊢
      omega
    · simpa [sumBy,hp] using ih ht
theorem addSum {α : Type} (l : List α) (f g : α → Nat) :
    sumBy l (fun x => f x + g x) = sumBy l f + sumBy l g := by
  induction l with
  | nil => simp [sumBy]
  | cons a t ih => simp [sumBy] at ih ⊢; omega
theorem two (h : Hole) (l : List Nat) (hl : l.Nodup) (m : Nat) :
    sumBy l (fun a => if touches h a then m else 0) ≤ 2*m := by
  have e : ∀ s : List Nat, sumBy s (fun a => if touches h a then m else 0) ≤
      sumBy s (fun a => if a=h.left+3 then m else 0) +
      sumBy s (fun a => if a+3=h.left+2*h.n then m else 0) := by
    intro s
    induction s with
    | nil => simp [sumBy]
    | cons a t ih =>
      have z : (if touches h a then m else 0) ≤ (if a=h.left+3 then m else 0) +
          (if a+3=h.left+2*h.n then m else 0) := by
        by_cases hit : touches h a
        · rw [if_pos hit]
          rcases hit with u|u <;> rw [if_pos u] <;> omega
        · rw [if_neg hit]; omega
      simp [sumBy] at ih ⊢
      omega
  have u := point l hl (fun a => a=h.left+3) (by intros; omega) m
  have v := point l hl (fun a => a+3=h.left+2*h.n) (by intros; omega) m
  have w := e l
  omega
theorem allLoad (gs : List Hole) (l : List Nat) (hl : l.Nodup) :
    sumBy l (load gs) ≤ 2*mass gs := by
  induction gs with
  | nil =>
    clear hl
    induction l with
    | nil => simp [sumBy]
    | cons x ys ih =>
      have e : load [] x = 0 := by simp [load,sumBy]
      simp [sumBy,e] at ih ⊢
      exact ih
  | cons h t ih =>
    have e : load (h::t) = fun a => (if touches h a then score h.n else 0)+load t a := by
      funext a; simp [load,sumBy]
    rw [e,addSum]
    have z := two h l hl (score h.n)
    have b : mass (h::t) = score h.n+mass t := by simp [mass,sumBy]
    rw [b]; omega
theorem select (gs : List Hole) (l : List Nat) (hl : l.Nodup) (n : l.length=19) :
    ∃ a ∈ l, 19*load gs a ≤ 2*mass gs := by
  apply Classical.byContradiction
  intro no
  have e : ∀ s : List Nat, (∀ a ∈ s, a ∈ l) →
      s.length*(2*mass gs+1) ≤ 19*sumBy s (load gs) := by
    intro s
    induction s with
    | nil => simp
    | cons a t ih =>
      intro sub
      have u := ih (fun x hx => sub x (by simp [hx]))
      have v : ¬ 19*load gs a ≤ 2*mass gs := fun h => no ⟨a,sub a (by simp),h⟩
      simp [sumBy,Nat.add_mul] at u ⊢
      omega
  have u := e l (fun _ hx => hx)
  rw [n] at u
  have z := allLoad gs l hl
  omega
theorem oneBirth (gs : List Hole) (hd : (gs.map Hole.left).Nodup) (a : Nat) :
    births gs a ≤ 1 := by
  have hp := point _ hd (fun x => a=x+3) (by intros; omega) 1
  apply Nat.le_trans _ hp
  clear hp hd
  induction gs with
  | nil => simp [births,sumBy]
  | cons h t ih =>
    simp [births,sumBy] at ih ⊢
    have v : (if h.n=3 ∧ a=h.left+3 then 1 else 0) ≤ (if a=h.left+3 then 1 else 0) := by
      split <;> split <;> omega
    omega
theorem contract (gs : List Hole) (distinct : (gs.map Hole.left).Nodup)
    (l : List Nat) (hl : l.Nodup) (n : l.length=19) :
    ∃ a∈l, 38*after gs a ≤ 21*mass gs+38 := by
  obtain ⟨a,ha,e⟩ := select gs l hl n
  exact ⟨a,ha,by have := agg gs a; have := oneBirth gs distinct a; omega⟩
theorem geometric (p : Nat → Nat) (stepBound : ∀ i, 38*p (i+1) ≤ 21*p i + 38) (n : Nat) :
    3^n*p n ≤ 2^n*p 0+3*3^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 3*p (n+1)≤2*p n+3 := by have := stepBound n; omega
    have q := Nat.mul_le_mul_left (3^n) e
    rw [Nat.mul_add, Nat.mul_left_comm (3^n) 3, Nat.mul_left_comm (3^n) 2,
      Nat.mul_comm (3^n) 3] at q
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (3^n) 3, Nat.mul_comm (2^n) 2,
      Nat.mul_assoc 3 (3^n), Nat.mul_assoc 2 (2^n)]
    omega
end Band
#print axioms Band.cap
#print axioms Band.contract
#print axioms Band.geometric

