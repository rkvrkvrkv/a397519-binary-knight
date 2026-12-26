/-
A397519: exact realization of recurring patterns and simultaneous infinite extensions.
Research project of Kirill Romashov, written by ChatGPT.
Lean 4, core only. No Mathlib.
-/
import Init

namespace KnightExtension

-- An exact arithmetic encoding: n = a * 2^(i+1) + r with a positive,
-- 0 <= r < 2^i. The display of 0 itself has one zero in position 0.
def ZeroAt (n i : Nat) : Prop :=
  (n = 0 ∧ i = 0) ∨ ∃ a r : Nat, 0 < a ∧ r < 2^i ∧ n = 2^(i+1)*a+r

def Apart (d i j : Nat) : Prop := i+d=j ∨ j+d=i

def Free (a : Nat → Nat) (t i : Nat) : Prop :=
  ∀ u j, ZeroAt (a u) j →
  (u+1=t → ¬ Apart 2 i j) ∧ (u+2=t → ¬ Apart 1 i j)

def Legal (a : Nat → Nat) (t n : Nat) : Prop :=
  ∀ i, ZeroAt n i → Free a t i

structure Greedy (a : Nat → Nat) : Prop where
  valid : ∀ t, Legal a t (a t)
  fresh : ∀ t s, s < t → a s ≠ a t
  minimal : ∀ t m, m < a t → Legal a t m → ∃ s, s < t ∧ a s = m

theorem eventually_large {a : Nat → Nat} (g : Greedy a) (b : Nat) :
    ∃ T, ∀ t, T ≤ t → b ≤ a t := by
  induction b with
  | zero => exact ⟨0, fun t _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨T, high⟩ := ih
    by_cases occ : ∃ t, a t = b
    · obtain ⟨s, hs⟩ := occ
      refine ⟨T+s+1, ?_⟩
      intro t ht
      have l := high t (by omega)
      have f := g.fresh t s (by omega)
      omega
    · refine ⟨T, ?_⟩
      intro t ht
      have l := high t ht
      have ne : a t ≠ b := fun h => occ ⟨t,h⟩
      omega

theorem up_to {a : Nat → Nat} (n : Nat) :
    ∃ b : Nat, ∀ i, i < n → a i < b := by
  induction n with
  | zero => exact ⟨0, by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+a n+1, ?_⟩
    intro i hi
    by_cases p : i<n
    · have l := hb i p
      omega
    · have e : i=n := by omega
      subst i
      omega

def Rec (a : Nat → Nat) (A : Nat → Prop) : Prop :=
  ∀ k n : Nat, ∃ t, n ≤ t ∧ ∀ i, i < k → A i → Free a t i

theorem bitZero {m b : Nat} (hm : 0 < m) (hb : b < 2) :
    ZeroAt (2*m+b) 0 ↔ b = 0 := by
  constructor
  · intro h
    rcases h with hz | ⟨x,y,hx,hy,e⟩
    · omega
    · simp at hy e
      omega
  · intro h
    subst b
    exact Or.inr ⟨m,0,hm,by decide,by simp⟩

theorem nextBit {m b : Nat} (hm : 0 < m) (hb : b < 2) (i : Nat) :
    ZeroAt (2*m+b) (i+1) ↔ ZeroAt m i := by
  constructor
  · intro h
    rcases h with h | ⟨x,y,hx,hy,e⟩
    · omega
    · rw [Nat.pow_succ] at hy
      rw [Nat.pow_succ, Nat.mul_right_comm] at e
      exact Or.inr ⟨x, y/2, hx, by omega, by omega⟩
  · intro h
    rcases h with h | ⟨x,y,hx,hy,e⟩
    · omega
    · refine Or.inr ⟨x,2*y+b,hx,?_,?_⟩
      · rw [Nat.pow_succ]
        omega
      · rw [Nat.pow_succ, Nat.mul_right_comm]
        omega

theorem ones (l : Nat) : ∃ m : Nat, l < m ∧ ∀ i, ¬ ZeroAt m i := by
  induction l with
  | zero =>
    refine ⟨1,by decide,?_⟩
    intro i hi
    rcases hi with h | ⟨x,y,hx,hy,e⟩
    · omega
    · have h : 0 < 2^i := Nat.pow_pos (by decide)
      have h' := Nat.mul_pos h hx
      rw [Nat.pow_succ, Nat.mul_right_comm] at e
      omega
  | succ l ih =>
    obtain ⟨m,lm,e⟩ := ih
    refine ⟨2*m+1,by omega,?_⟩
    intro i hi
    cases i with
    | zero => have bad := (bitZero (m:=m) (b:=1) (by omega) (by decide)).mp hi; omega
    | succ i => exact e i ((nextBit (m:=m) (b:=1) (by omega) (by decide) i).mp hi)

theorem realize (k l : Nat) (A : Nat → Prop) :
    ∃ m : Nat, l < m ∧ ∀ i, ZeroAt m i ↔ (i < k ∧ A i) := by
  induction k generalizing A with
  | zero =>
    obtain ⟨m,h,u⟩ := ones l
    exact ⟨m,h,fun i => ⟨fun z => False.elim (u i z),fun q => False.elim (Nat.not_lt_zero i q.1)⟩⟩
  | succ k ih =>
    obtain ⟨m,h,u⟩ := ih (fun i => A (i+1))
    have hm : 0 < m := by omega
    have digit : ∃ b : Nat, b < 2 ∧ (b = 0 ↔ A 0) := by
      by_cases h0 : A 0
      · exact ⟨0,by decide,by simp [h0]⟩
      · exact ⟨1,by decide,by simp [h0]⟩
    obtain ⟨b,hb,h0⟩ := digit
    refine ⟨2*m+b,by omega,?_⟩
    intro i
    cases i with
    | zero => rw [bitZero hm hb,h0]; simp
    | succ i => rw [nextBit hm hb,u i]; simp

theorem exact_at {a : Nat → Nat} (g : Greedy a) {A : Nat → Prop}
    (r : Rec a A) (k n : Nat) :
    ∃ s, n ≤ s ∧ ∀ i, ZeroAt (a s) i ↔ (i < k ∧ A i) := by
  obtain ⟨l,hl⟩ := up_to (a:=a) n
  obtain ⟨m,hm,em⟩ := realize k l A
  obtain ⟨T,ht⟩ := eventually_large g (m+1)
  obtain ⟨t,lt,fr⟩ := r k T
  have lg : Legal a t m := by
    intro i hi
    have e := (em i).mp hi
    exact fr i e.1 e.2
  obtain ⟨s,_,hs⟩ := g.minimal t m (ht t lt) lg
  refine ⟨s,?_,?_⟩
  · by_cases sl : s < n
    · have bad := hl s sl
      omega
    · omega
  · rw [hs]; exact em

def Often (P : Nat → Prop) : Prop := ∀ n : Nat, ∃ t, n ≤ t ∧ P t

theorem splitOften (P U : Nat → Prop) (h : Often P) :
    ∃ B : Prop, Often (fun t => P t ∧ (U t ↔ B)) := by
  by_cases v : Often (fun t => P t ∧ U t)
  · refine ⟨True,?_⟩
    intro n
    obtain ⟨t,ht,hp,hu⟩ := v n
    exact ⟨t,ht,hp,by simp [hu]⟩
  · unfold Often at v
    have v' : ∃ b, ¬ ∃ t, b ≤ t ∧ (P t ∧ U t) := Classical.not_forall.mp v
    obtain ⟨b,hb⟩ := v'
    refine ⟨False,?_⟩
    intro n
    obtain ⟨t,ht,hp⟩ := h (b+n)
    have hu : ¬ U t := fun y => hb ⟨t,by omega,hp,y⟩
    exact ⟨t,by omega,hp,by simp [hu]⟩

def Pool := {P : Nat → Prop // Often P}
noncomputable def chosen (P : Pool) (U : Nat → Prop) : Prop :=
  Classical.choose (splitOften P.val U P.property)
noncomputable def narrow (P : Pool) (U : Nat → Prop) : Pool :=
  ⟨fun t => P.val t ∧ (U t ↔ chosen P U), Classical.choose_spec (splitOften P.val U P.property)⟩
noncomputable def filt (P : Pool) (V : Nat → Nat → Prop) : Nat → Pool
  | 0 => P
  | k+1 => narrow (filt P V k) (fun t => V t k)

theorem diagonal (P : Pool) (V : Nat → Nat → Prop) :
    ∃ B : Nat → Prop, ∀ k n, ∃ t, n ≤ t ∧ P.val t ∧ ∀ i, i < k → (V t i ↔ B i) := by
  let B := fun i => chosen (filt P V i) (fun t => V t i)
  have aux : ∀ k t, (filt P V k).val t → P.val t ∧ ∀ i, i < k → (V t i ↔ B i) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      exact ⟨ht,by intro i hi; omega⟩
    | succ k ih =>
      intro t ht
      rw [filt] at ht
      have q := ih t ht.1
      refine ⟨q.1,?_⟩
      intro i hi
      by_cases hit : i = k
      · subst i; exact ht.2
      · exact q.2 i (by omega)
  refine ⟨B,?_⟩
  intro k n
  obtain ⟨t,ht,mem⟩ := (filt P V k).property n
  exact ⟨t,ht,aux k t mem⟩

def Quiet (a : Nat → Nat) (t : Nat) : Prop :=
  ∀ i, ZeroAt (a t) i ↔ (i = 1 ∨ i = 4)

def NoJoint (a : Nat → Nat) : Prop :=
  ∀ j, 9 ≤ j → ∃ n, ∀ t, n ≤ t → Free a t 1 → Free a t 4 →
    Free a t j → ¬ Free a t (j+2)

def Hits (B : Nat → Prop) : Prop :=
  ∀ i, 7 ≤ i → B i ∨ B (i+2) ∨ B (i+4) ∨ B (i+6)

theorem gap {a : Nat → Nat} (g : Greedy a) (e : NoJoint a) (i : Nat)
    (li : 7 ≤ i) :
    ∃ n, ∀ t, n ≤ t → Quiet a t →
    ZeroAt (a (t+1)) i ∨ ZeroAt (a (t+1)) (i+2) ∨
    ZeroAt (a (t+1)) (i+4) ∨ ZeroAt (a (t+1)) (i+6) := by
  obtain ⟨n,hn⟩ := e (i+2) (by omega)
  refine ⟨n,?_⟩
  intro t ht x
  by_cases z0 : ZeroAt (a (t+1)) i
  · exact Or.inl z0
  by_cases z1 : ZeroAt (a (t+1)) (i+2)
  · exact Or.inr (Or.inl z1)
  by_cases z2 : ZeroAt (a (t+1)) (i+4)
  · exact Or.inr (Or.inr (Or.inl z2))
  by_cases z3 : ZeroAt (a (t+1)) (i+6)
  · exact Or.inr (Or.inr (Or.inr z3))
  have ok : ∀ j, (j=1 ∨ j=4 ∨ j=i+2 ∨ j=i+4) → Free a (t+2) j := by
    intro j js u l zl
    constructor
    · intro hu d
      have hu' : u = t+1 := by omega
      subst u
      have o := (g.valid (t+1) l zl t 1 ((x 1).mpr (Or.inl rfl))).1 rfl
      have f := (g.valid (t+1) l zl t 4 ((x 4).mpr (Or.inr rfl))).1 rfl
      unfold Apart at o f d
      have nz0 : l ≠ i := fun e => z0 (e ▸ zl)
      have nz1 : l ≠ i+2 := fun e => z1 (e ▸ zl)
      have nz2 : l ≠ i+4 := fun e => z2 (e ▸ zl)
      have nz3 : l ≠ i+6 := fun e => z3 (e ▸ zl)
      omega
    · intro hu d
      have hu' : u = t := by omega
      subst u
      have o := (x l).mp zl
      unfold Apart at d
      omega
  exact False.elim (hn (t+2) (by omega) (ok 1 (by omega)) (ok 4 (by omega))
    (ok (i+2) (by omega)) (ok (i+4) (by omega)))

theorem dense_extension {a : Nat → Nat} (g : Greedy a) (e : NoJoint a)
    (r : Rec a (fun i => i = 1 ∨ i = 4)) :
    ∃ B, Rec a B ∧ Hits B := by
  have q : Often (Quiet a) := by
    intro n
    obtain ⟨t,ht,xt⟩ := exact_at g r 5 n
    refine ⟨t,ht,?_⟩
    intro i
    rw [xt i]
    omega
  let P : Pool := ⟨Quiet a,q⟩
  obtain ⟨B,hB⟩ := diagonal P (fun t i => ZeroAt (a (t+1)) i)
  refine ⟨B,?_,?_⟩
  · intro k n
    obtain ⟨t,ht,_,b⟩ := hB k n
    refine ⟨t+1,by omega,?_⟩
    intro i hi bi
    exact g.valid (t+1) i ((b i hi).mpr bi)
  · intro i li
    obtain ⟨n,u⟩ := gap g e i li
    obtain ⟨t,ht,quiet,b⟩ := hB (i+7) n
    have hit := u t ht quiet
    change (∀ i', i' < i+7 → (ZeroAt (a (t+1)) i' ↔ B i')) at b
    rw [b i (by omega), b (i+2) (by omega), b (i+4) (by omega), b (i+6) (by omega)] at hit
    exact hit

#check exact_at
#check diagonal
#check dense_extension

-- Duality for arbitrary recurring masks, finite or infinite.
def Independent (D : Nat → Prop) : Prop :=
  ∀ i j, D i → D j → ¬ Apart 1 i j

def Maximal (a : Nat → Nat) (D : Nat → Prop) : Prop :=
  ∀ V, Rec a V → Independent V → (∀ i, D i → V i) → (∀ i, V i → D i)

def Miss (d : Nat) (S : Nat → Prop) (i : Nat) : Prop :=
  ∀ j, S j → ¬ Apart d i j

def NextTwo (D Y : Nat → Prop) (i : Nat) : Prop :=
  Miss 1 D i ∧ Miss 2 Y i

theorem dual {a : Nat → Nat} (g : Greedy a) {D : Nat → Prop} (r : Rec a D) :
    ∃ Y, Rec a Y ∧ (∀ i, D i → Miss 2 Y i) ∧ Rec a (NextTwo D Y) := by
  let s := fun k => Classical.choose (exact_at g r k k)
  have ex : ∀ k, k ≤ s k ∧ ∀ i, ZeroAt (a (s k)) i ↔ (i < k ∧ D i) :=
    fun k => Classical.choose_spec (exact_at g r k k)
  let P : Pool := ⟨fun _ => True, fun n => ⟨n,Nat.le_refl n,True.intro⟩⟩
  obtain ⟨Y,b⟩ := diagonal P (fun k i => ZeroAt (a (s k+1)) i)
  refine ⟨Y,?_,?_,?_⟩
  · intro l n
    obtain ⟨k,hk,_,v⟩ := b l n
    have e := (ex k).1
    refine ⟨s k+1,by omega,?_⟩
    intro i hi y
    exact g.valid _ _ ((v i hi).mpr y)
  · intro i di j y d
    obtain ⟨k,hk,_,v⟩ := b (j+1) (i+1)
    have z := ((ex k).2 i).mpr ⟨by omega,di⟩
    have bad := (g.valid (s k+1) j ((v j (by omega)).mpr y) (s k) i z).1 rfl
    unfold Apart at d bad
    omega
  · intro l n
    obtain ⟨k,hk,_,v⟩ := b (l+2) n
    have e := (ex k).1
    refine ⟨s k+2,by omega,?_⟩
    intro i hi h u j z
    constructor
    · intro hu d
      have eq : u = s k+1 := by omega
      subst u
      have hj : j < l+2 := by unfold Apart at d; omega
      exact h.2 j ((v j hj).mp z) d
    · intro hu d
      have eq : u = s k := by omega
      subst u
      exact h.1 j ((((ex k).2 j).mp z).2) d

theorem maximal_dual {a : Nat → Nat} (g : Greedy a) {D : Nat → Prop}
    (r : Rec a D) (ind : Independent D) (mx : Maximal a D) :
    ∃ Y, Rec a Y ∧ ∀ i, D i ↔ NextTwo D Y i := by
  obtain ⟨Y,yr,miss,rz⟩ := dual g r
  refine ⟨Y,yr,?_⟩
  have one : ∀ i, D i → NextTwo D Y i :=
    fun i di => ⟨fun j dj => ind i j di dj,miss i di⟩
  intro i
  refine ⟨one i,?_⟩
  intro h
  let V := fun j => D j ∨ j=i
  have vr : Rec a V := by
    intro k n
    obtain ⟨t,ht,v⟩ := rz k n
    refine ⟨t,ht,?_⟩
    intro j hj d
    apply v j hj
    rcases d with d|e
    · exact one j d
    · subst j; exact h
  have vi : Independent V := by
    intro u v du dv d
    rcases du with du|eu <;> rcases dv with dv|ev
    · exact ind u v du dv d
    · subst v
      exact h.1 u du (Or.symm d)
    · subst u; exact h.1 v dv d
    · unfold Apart at d; omega
  exact mx V vr vi (fun _ q => Or.inl q) i (Or.inr rfl)

#check dual
#check maximal_dual
-- Extending any independent recurring set, without a maximality axiom.
def Inc (D V : Nat → Prop) : Prop := ∀ j, D j → V j
def Join (D : Nat → Prop) (i j : Nat) : Prop := D j ∨ j=i
def Good (a : Nat → Nat) (D : Nat → Prop) : Prop := Rec a D ∧ Independent D

theorem downGood {a : Nat → Nat} {U V : Nat → Prop} (h : Good a V)
    (u : Inc U V) : Good a U := by
  constructor
  · intro l n
    obtain ⟨t,ht,fr⟩ := h.1 l n
    exact ⟨t,ht,fun i hi di => fr i hi (u i di)⟩
  · exact fun i j di dj => h.2 i j (u i di) (u j dj)

noncomputable def enlarge (a : Nat → Nat) (D : Nat → Prop) (i : Nat) : Nat → Prop :=
  fun j => D j ∨ (Good a (Join D i) ∧ j=i)
noncomputable def stages (a : Nat → Nat) (D : Nat → Prop) : Nat → Nat → Prop
  | 0 => D
  | i+1 => enlarge a (stages a D i) i

theorem stages_good {a : Nat → Nat} {D : Nat → Prop} (h : Good a D) (i : Nat) :
    Good a (stages a D i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [stages]
    by_cases g : Good a (Join (stages a D i) i)
    · apply downGood g
      intro j dj
      rcases dj with d | u
      · exact Or.inl d
      · exact Or.inr u.2
    · apply downGood ih
      intro j dj
      rcases dj with d | u
      · exact d
      · exact False.elim (g u.1)

theorem stages_mono {a : Nat → Nat} {D : Nat → Prop} {l n : Nat} (h : l ≤ n) :
    Inc (stages a D l) (stages a D n) := by
  intro i di
  induction n with
  | zero =>
    have e : l = 0 := by omega
    subst l; exact di
  | succ n ih =>
    by_cases p : l ≤ n
    · rw [stages]
      exact Or.inl (ih p)
    · have e : l = n + 1 := by omega
      subst l; exact di

theorem stable_bit {a : Nat → Nat} {D : Nat → Prop} {u k i : Nat}
    (lt : i < k) (v : stages a D u i) : stages a D k i := by
  induction u with
  | zero => exact stages_mono (Nat.zero_le k) i v
  | succ u ih =>
    rw [stages] at v
    rcases v with v | add
    · exact ih v
    · have p := add.2
      have g : stages a D (u+1) i := by rw [stages]; exact Or.inr add
      exact stages_mono (by omega : u+1 ≤ k) i g

theorem maximal_exists {a : Nat → Nat} {A : Nat → Prop} (good : Good a A) :
    ∃ D, Inc A D ∧ Good a D ∧ Maximal a D := by
  let D := fun j => ∃ k, stages a A k j
  have gd : Good a D := by
    constructor
    · intro l n
      obtain ⟨t,ht,fr⟩ := (stages_good good l).1 l n
      refine ⟨t,ht,?_⟩
      intro i hi d
      obtain ⟨k,v⟩ := d
      exact fr i hi (stable_bit hi v)
    · intro i j di dj
      obtain ⟨k,dk⟩ := di
      obtain ⟨l,dl⟩ := dj
      exact (stages_good good (i+j+1)).2 i j
        (stable_bit (by omega) dk) (stable_bit (by omega) dl)
  refine ⟨D,fun i di => ⟨0,di⟩,gd,?_⟩
  intro V rv iv sub i vi
  have add : Good a (Join (stages a A i) i) := by
    apply downGood (V:=V) (a:=a) ⟨rv,iv⟩
    intro j dj
    rcases dj with d|e
    · exact sub j ⟨i,d⟩
    · subst j; exact vi
  refine ⟨i+1,?_⟩
  rw [stages]
  exact Or.inr ⟨add,rfl⟩

-- A seven-column hole forces markers in both parities in ONE other mask.
theorem source {D Y : Nat → Prop} (eq : ∀ i, D i ↔ NextTwo D Y i)
    {i : Nat} (d : ¬ D i) (m : Miss 1 D i) : ∃ j, Y j ∧ Apart 2 i j := by
  by_cases h : ∃ j, Y j ∧ Apart 2 i j
  · exact h
  · exact False.elim (d ((eq i).mpr ⟨m,fun j y l => h ⟨j,y,l⟩⟩))

def Double (Y : Nat → Prop) (c : Nat) : Prop :=
  ∃ i j, Y i ∧ Y (i+2) ∧ Y j ∧ Y (j+2) ∧
  i ≤ c+3 ∧ c ≤ i+5 ∧ j ≤ c+3 ∧ c ≤ j+5 ∧ i%2 ≠ j%2

theorem seven {D Y : Nat → Prop} (eq : ∀ i, D i ↔ NextTwo D Y i)
    {c : Nat} (hc : 3 ≤ c)
    (hole : ∀ i, i ≤ c+3 → c ≤ i+3 → ¬ D i) : Double Y c := by
  have aux : ∀ i, i ≤ c+2 → c ≤ i+2 → ∃ j, Y j ∧ Apart 2 i j := by
    intro i le ge
    apply source eq (hole i (by omega) (by omega))
    intro j dj d
    unfold Apart at d
    exact hole j (by omega) (by omega) dj
  obtain ⟨u,yu,du⟩ := aux c (by omega) (by omega)
  unfold Apart at du
  obtain ⟨v,yv,dv⟩ := aux u (by omega) (by omega)
  unfold Apart at dv
  have mid : ∃ k, Apart 1 c k ∧ Apart 1 k u := by
    rcases du with h | h
    · exact ⟨c+1,Or.inl rfl,Or.inl (by omega)⟩
    · exact ⟨u+1,Or.inr (by omega),Or.inr rfl⟩
  obtain ⟨k,l,r⟩ := mid
  unfold Apart at l r
  obtain ⟨x,yx,dx⟩ := aux k (by omega) (by omega)
  unfold Apart at dx
  have miss : Miss 1 D x := by
    intro i di h
    have nd := ((eq i).mp di).2 u yu
    unfold Apart at h nd
    exact hole i (by omega) (by omega) di
  obtain ⟨w,yw,dw⟩ := source eq (hole x (by omega) (by omega)) miss
  unfold Apart at dw
  have marker : ∀ p q, Y p → Y q → (p+2=q ∨ q+2=p) → Y (min p q) ∧ Y (min p q+2) := by
    intro p q yp yq pq
    rcases pq with e | e
    · rw [Nat.min_eq_left (by omega : p ≤ q), e]; exact ⟨yp,yq⟩
    · rw [Nat.min_eq_right (by omega : q ≤ p), e]; exact ⟨yq,yp⟩
  have f := marker u v yu yv dv
  have g := marker x w yx yw dw
  refine ⟨min u v,min x w,f.1,f.2,g.1,g.2,?_,?_,?_,?_,?_⟩ <;> omega

theorem alternative {a : Nat → Nat} (g : Greedy a) {A : Nat → Prop} (r : Rec a A)
    (ind : Independent A) :
    ∃ D Y, Inc A D ∧ Good a D ∧ Rec a Y ∧
      ∀ c, 3 ≤ c → (∀ i, i ≤ c+3 → c ≤ i+3 → ¬ D i) → Double Y c := by
  obtain ⟨D,inc,gd,mx⟩ := maximal_exists (a:=a) (A:=A) ⟨r,ind⟩
  obtain ⟨Y,ry,eq⟩ := maximal_dual g gd.1 gd.2 mx
  exact ⟨D,Y,inc,gd,ry,fun _ hc hole => seven eq hc hole⟩

#check maximal_exists
#check seven
#check alternative
end KnightExtension
