import Init
namespace Switch
def total (L : List Nat) (f : Nat → Nat) := (L.map f).sum
theorem cons (x : Nat) (xs : List Nat) (f : Nat → Nat) :
    total (x::xs) f = f x + total xs f := by simp [total]
theorem monotone (xs : List Nat) (f g : Nat → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [cons,cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))
theorem constant (xs : List Nat) (n : Nat) :
    total xs (fun _ => n) = xs.length*n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem add (xs : List Nat) (f g : Nat → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [cons,cons,cons,ih];omega
theorem scale (xs : List Nat) (m : Nat) (f : Nat → Nat) :
    total xs (fun x => f x*m) = total xs f*m := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [cons,cons,ih,Nat.add_mul]
theorem interchange (xs ys : List Nat) (f : Nat → Nat → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    have z : ∀ g : Nat → Nat, total [] g=0 := by intro g;rfl
    simp only [z,constant,Nat.mul_zero]
  | cons x xs ih =>
    rw [cons,ih]
    simp only [cons]
    exact (add ys (f x) (fun y => total xs (fun z => f z y))).symm
def unit (b : Bool) : Nat := if b then 1 else 0
def count (xs : List Nat) (b : Nat → Bool) := total xs (fun x => unit (b x))

theorem common (xs : List Nat) (t : Nat → Nat) (pos : ∀ x ∈ xs, 0<t x) :
    ∃ c, 0<c ∧ ∀ x ∈ xs, t x ∣ c := by
  induction xs with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons x xs ih =>
    obtain ⟨m,hm,div⟩ := ih (fun y hy => pos y (by simp [hy]))
    refine ⟨t x*m,Nat.mul_pos (pos x (by simp)) hm,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|e
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (div _ e) _

/-- A word can pay at most one unit after normalization by switch count. -/
theorem oneWord (xs : List Nat) (p : Nat → Bool) (t : Nat → Nat) (c d : Nat)
    (div : ∀ x ∈ xs, t x ∣ c)
    (charged : count xs p ≤ d)
    (few : ∀ x ∈ xs, p x = true → d ≤ t x) :
    total xs (fun x => unit (p x)*(c/t x)) ≤ c := by
  have cmp : ∀ x ∈ xs,
      unit (p x)*(c/t x)*d ≤ unit (p x)*c := by
    intro x hx
    by_cases h : p x=true
    · simp [unit,h]
      have a := Nat.mul_le_mul_left (c/t x) (few x hx h)
      rwa [Nat.div_mul_cancel (div _ hx)] at a
    · simp [unit,h]
  by_cases z : d=0
  · have eq : ∀ x ∈ xs, unit (p x) ≤ 0 := by
      intro x hx
      have hh : ∀ (ys : List Nat), x ∈ ys → unit (p x) ≤ count ys p := by
        intro ys;induction ys with
        | nil => simp
        | cons a ys ih =>
          intro ha
          unfold count;rw [cons]
          rcases List.mem_cons.mp ha with rfl | h
          · omega
          · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
      exact Nat.le_trans (hh xs hx) (by omega)
    have k := monotone xs (fun x => unit (p x)*(c/t x)) (fun _ => 0)
      (by intro x hx; have h := eq x hx;rw [show unit (p x)=0 by omega,Nat.zero_mul];omega)
    rw [constant,Nat.mul_zero] at k
    exact Nat.le_trans k (Nat.zero_le _)
  have k := monotone xs _ _ cmp
  rw [scale,scale] at k
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<d)
  rw [Nat.mul_comm c d]
  exact Nat.le_trans k (Nat.mul_le_mul_right _ charged)

/-- Weighted double count with arbitrary and unequal switch counts.
    xs and ys serve as enumerations of labels and words, respectively. -/
theorem weighted (xs ys : List Nat) (inc : Nat → Nat → Bool)
    (t d : Nat → Nat) (A : Nat)
    (pos : ∀ s ∈ xs, 0<t s)
    (large : ∀ s ∈ xs, A*t s ≤ count ys (inc s))
    (charge : ∀ w ∈ ys, count xs (fun s => inc s w) ≤ d w)
    (few : ∀ w ∈ ys, ∀ s ∈ xs, inc s w = true → d w ≤ t s) :
    xs.length*A ≤ ys.length := by
  obtain ⟨c,hc,div⟩ := common xs t pos
  let f := fun s w => unit (inc s w)*(c/t s)
  have lower : ∀ s ∈ xs, A*c ≤ total ys (f s) := by
    intro s hs
    dsimp [f]
    rw [scale]
    have z := Nat.mul_le_mul_right (c/t s) (large s hs)
    rw [Nat.mul_assoc, Nat.mul_comm (t s),Nat.div_mul_cancel (div s hs)] at z
    exact z
  have hi : ∀ w ∈ ys, total xs (fun s => f s w) ≤ c := by
    intro w hw
    exact oneWord xs (fun s => inc s w) t c (d w) div (charge w hw) (few w hw)
  have left := monotone xs (fun _ => A*c) (fun s => total ys (f s)) lower
  have right := monotone ys (fun w => total xs (fun s => f s w)) (fun _ => c) hi
  rw [constant,interchange xs ys f,← Nat.mul_assoc] at left
  rw [constant] at right
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans left right) hc

/-- Disjoint slots. Coordinates are translated so that subtraction clips
    only outside the index interval. -/
theorem separate {s t x B : Nat} (hb : B>0) (h : s<t)
   (left : x ≤ 40*B*s+7*B) (right : 40*B*t ≤ x) : False := by
  have hi := Nat.mul_le_mul_left (40*B) (show s+1 ≤ t by omega)
  rw [Nat.mul_succ] at hi
  omega
theorem bonus (k : Nat) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega

/-- Cutting a new incompatible neighbourhood out of a loose net. -/
theorem bridge {l b c r a g : Nat}
    (h : 10 ≤ g) (lm : b ≤ l+g) (nearL : a ≤ b+4)
    (nearR : c ≤ a+4) (rm : r ≤ c+g) : r ≤ l+4*g := by omega
example : (count [0,1,2,3] (fun n => decide (n≤2))) = 3 := by decide
example : (2^24:Nat) * 2^30 > 2^52 := by decide
#print axioms weighted
#print axioms separate
#print axioms bonus
#print axioms bridge
end Switch

