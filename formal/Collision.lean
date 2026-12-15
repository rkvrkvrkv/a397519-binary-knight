import SingleZero

/-!
# An exponential lower bound on lost products for base-four words on 2 and 3

Only Init and the general counting lemmas of SingleZero are used.
The digit automaton counts solutions of 49*x = 61*y. The final theorem
counts unordered factor pairs, including the diagonal, and subtracts
the number of distinct product values. No upper estimate is assumed.
-/

namespace Collision

inductive Word : Nat → Nat → Prop where
  | nil : Word 0 0
  | put {n v d : Nat} : Word n v → (d = 2 ∨ d = 3) → Word (n+1) (4*v+d)

theorem bounds {n v : Nat} (h : Word n v) :
    v < 4^n ∧ 2*4^n ≤ 3*v+2 := by
  induction h with
  | nil => decide
  | put h digit ih => rw [Nat.pow_succ]; omega

def Many (m : Nat) (P : Nat → Prop) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i < m → P (f i)) ∧
    ∀ i j, i < m → j < m → f i = f j → i = j

def Fits (n : Nat) (s : Int) (x : Nat) : Prop :=
  Word n x ∧ ∃ y, Word n y ∧ 49*(x : Int) - 61*(y : Int) = s

theorem appendDigits {n a b x : Nat} {s t : Int} (h : Fits n s x)
    (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3)
    (eq : 4*s+49*(a : Int)-61*(b : Int) = t) :
    Fits (n+1) t (4*x+a) := by
  obtain ⟨hx,y,hy,bal⟩ := h
  exact ⟨.put hx ha, 4*y+b, .put hy hb, by omega⟩

theorem push {n m a b : Nat} {s t : Int} (h : Many m (Fits n s))
    (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3)
    (eq : 4*s+49*(a : Int)-61*(b : Int) = t) :
    Many m (Fits (n+1) t) := by
  obtain ⟨f,valid,inj⟩ := h
  exact ⟨fun i => 4*f i+a, fun i hi => appendDigits (valid i hi) ha hb eq,
    fun i j hi hj e => inj i j hi hj (by dsimp at e; omega)⟩

theorem merge {n m l : Nat} {s u t : Int}
    (h : Many m (Fits n s)) (k : Many l (Fits n u))
    (hs : 4*s+49*2-61*2 = t) (hu : 4*u+49*3-61*3 = t) :
    Many (m+l) (Fits (n+1) t) := by
  obtain ⟨f,pf,fi⟩ := h
  obtain ⟨g,pg,gi⟩ := k
  refine ⟨fun i => if i < m then 4*f i+2 else 4*g (i-m)+3, ?_, ?_⟩
  · intro i hi
    dsimp
    split
    · exact appendDigits (pf i (by omega)) (.inl rfl) (.inl rfl) hs
    · exact appendDigits (pg (i-m) (by omega)) (.inr rfl) (.inr rfl) hu
  · intro i j hi hj eq
    dsimp at eq
    split at eq <;> split at eq
    · exact fi i j (by omega) (by omega) (by omega)
    · omega
    · omega
    · have := gi (i-m) (j-m) (by omega) (by omega) (by omega)
      omega

/- Each row below lists the incoming edges for that state. The proof
of realizable verifies each digit label by the balance equation. -/
inductive State where
  | m5
  | m4
  | s0
  | s5
  | s8
  | s9
  | s11
  | s12
  | s15
  | s20
  | s24
  | s25
  deriving DecidableEq

def offset : State → Int
  | .m5 => -5
  | .m4 => -4
  | .s0 => 0
  | .s5 => 5
  | .s8 => 8
  | .s9 => 9
  | .s11 => 11
  | .s12 => 12
  | .s15 => 15
  | .s20 => 20
  | .s24 => 24
  | .s25 => 25

def weight : State → Nat
  | .m5 => 3
  | .m4 => 12
  | .s0 => 5
  | .s5 => 2
  | .s8 => 16
  | .s9 => 8
  | .s11 => 8
  | .s12 => 16
  | .s15 => 2
  | .s20 => 5
  | .s24 => 12
  | .s25 => 3

def step (v : State → Nat) : State → Nat
  | .m5 => v .s20
  | .m4 => v .s5 + v .s8
  | .s0 => v .s9
  | .s5 => v .m5
  | .s8 => v .s8 + v .s11
  | .s9 => v .m4
  | .s11 => v .s24
  | .s12 => v .s9 + v .s12
  | .s15 => v .s25
  | .s20 => v .s11
  | .s24 => v .s12 + v .s15
  | .s25 => v .s0

def paths : Nat → State → Nat
  | 0 => fun s => if s = .s0 then 1 else 0
  | n+1 => step (paths n)

/-- All counted choices yield different first words. -/
theorem realizable (n : Nat) (s : State) :
    Many (paths n s) (Fits n (offset s)) := by
  induction n generalizing s with
  | zero =>
    by_cases h : s = .s0
    · subst s
      refine ⟨fun _ => 0, fun i _ => ⟨.nil, 0, .nil, by dsimp; decide⟩, ?_⟩
      simp [paths]
    · simp [paths, h, Many]
  | succ n ih =>
    cases s
    · exact push (a := 2) (b := 3) (ih .s20) (by decide) (by decide) (by decide)
    · exact merge (ih .s5) (ih .s8) (by decide) (by decide)
    · exact push (a := 3) (b := 3) (ih .s9) (by decide) (by decide) (by decide)
    · exact push (a := 3) (b := 2) (ih .m5) (by decide) (by decide) (by decide)
    · exact merge (ih .s8) (ih .s11) (by decide) (by decide)
    · exact push (a := 3) (b := 2) (ih .m4) (by decide) (by decide) (by decide)
    · exact push (a := 2) (b := 3) (ih .s24) (by decide) (by decide) (by decide)
    · exact merge (ih .s9) (ih .s12) (by decide) (by decide)
    · exact push (a := 2) (b := 3) (ih .s25) (by decide) (by decide) (by decide)
    · exact push (a := 2) (b := 2) (ih .s11) (by decide) (by decide) (by decide)
    · exact merge (ih .s12) (ih .s15) (by decide) (by decide)
    · exact push (a := 3) (b := 2) (ih .s0) (by decide) (by decide) (by decide)

theorem monotone {v w : State → Nat} (h : ∀ s, v s ≤ w s) (s : State) :
    step v s ≤ step w s := by
  cases s
  · exact h .s20
  · exact Nat.add_le_add (h .s5) (h .s8)
  · exact h .s9
  · exact h .m5
  · exact Nat.add_le_add (h .s8) (h .s11)
  · exact h .m4
  · exact h .s24
  · exact Nat.add_le_add (h .s9) (h .s12)
  · exact h .s25
  · exact h .s11
  · exact Nat.add_le_add (h .s12) (h .s15)
  · exact h .s0

theorem scale (c : Nat) (v : State → Nat) (s : State) :
    step (fun t => c*v t) s = c*step v s := by
  cases s <;> simp [step, Nat.mul_add]

theorem growth (r : Nat) (s : State) :
    3^r * weight s ≤ 2^r * paths (16+r) s := by
  induction r generalizing s with
  | zero =>
    cases s <;> decide
  | succ r ih =>
    have h := monotone (v := fun i => 3^r * weight i)
      (w := fun i => 2^r * paths (16+r) i) ih s
    rw [scale, scale] at h
    have cert : 3 * weight s ≤ 2 * step weight s := by cases s <;> decide
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
    have hk : 16+r.succ = (16+r)+1 := by omega
    rw [hk, paths]
    apply Nat.le_trans (Nat.mul_le_mul_left (3^r) cert)
    rw [Nat.mul_left_comm (3^r) 2, Nat.mul_left_comm (2^r) 2]
    exact Nat.mul_le_mul_left _ h

/- An unordered pair is encoded as B*x+y with x ≥ y and B=4^k. -/

def Pair (k p : Nat) : Prop :=
  Word k (p / 4^k) ∧ Word k (p % 4^k) ∧ p % 4^k ≤ p / 4^k

def value (k p : Nat) := (p / 4^k) * (p % 4^k)

def Product (k z : Nat) : Prop :=
  ∃ x y, Word k x ∧ Word k y ∧ x*y = z

def loser (k p : Nat) : Prop :=
  Pair k p ∧ ∃ q, Pair k q ∧ q < p ∧ value k q = value k p

def size (k : Nat) := 4^k * 4^k

noncomputable def loss (k : Nat) :=
  Knight.count (Pair k) (size k) - Knight.count (Product k) (size k)

theorem digits {B x y : Nat} (hy : y < B) :
    (B*x+y)/B = x ∧ (B*x+y)%B = y := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < B),
    Nat.div_eq_of_lt hy, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  exact ⟨rfl,rfl⟩

theorem makePair {k x y : Nat} (hx : Word k x) (hy : Word k y) (le : y ≤ x) :
    4^k*x+y < size k ∧ Pair k (4^k*x+y) ∧ value k (4^k*x+y) = x*y := by
  obtain ⟨dx,dy⟩ := digits (x := x) (bounds hy).1
  have cap := Nat.mul_le_mul_left (4^k) (show x+1 ≤ 4^k from (bounds hx).1)
  rw [Nat.mul_succ] at cap
  have := (bounds hy).1
  unfold size Pair value
  rw [dx,dy]
  exact ⟨by omega, ⟨hx,hy,le⟩,rfl⟩

theorem firstRep (k z : Nat) (h : Product k z) :
    ∃ p, p < size k ∧ (Pair k p ∧ ¬ loser k p) ∧ value k p = z := by
  obtain ⟨x,y,hx,hy,e⟩ := h
  have existsRep : ∃ p, p < size k ∧ Pair k p ∧ value k p = z := by
    rcases Nat.le_total y x with h | h
    · rw [← e]
      exact ⟨_,makePair hx hy h⟩
    · rw [← e, Nat.mul_comm]
      exact ⟨_,makePair hy hx h⟩
  obtain ⟨p,hp,pair,val⟩ := existsRep
  clear hx hy e x y
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : loser k p
    · obtain ⟨_,q,hq,lt,v⟩ := h
      exact ih q lt (by omega) hq (v.trans val)
    · exact ⟨p,hp,⟨pair,h⟩,val⟩

theorem loss_covers (k : Nat) : Knight.count (loser k) (size k) ≤ loss k := by
  have repr := Knight.count_le (Product k) (fun p => Pair k p ∧ ¬ loser k p)
    (fun z p => value k p = z) (size k) (size k)
    (fun z _ hz => firstRep k z hz) (fun _ _ _ a b => a.symm.trans b)
  have splitCount (N : Nat) :
      Knight.count (Pair k) N =
        Knight.count (loser k) N + Knight.count (fun p => Pair k p ∧ ¬ loser k p) N := by
    induction N with
    | zero => rfl
    | succ n ih =>
      rw [Knight.count, Knight.count, Knight.count]
      by_cases h : loser k n
      · simp only [h, h.1, if_true, not_true, and_false, if_false]
        omega
      · by_cases hp : Pair k n <;> simp [h,hp] <;> omega
  unfold loss
  have := splitCount (size k)
  omega

theorem separate {k x y u v : Nat} (hk : 1 ≤ k)
    (hy : Word k y) (hu : Word k u)
    (e : 49*x = 61*y) (f : 49*u = 61*v) : v < x := by
  have p := Nat.pow_le_pow_right (n := 4) (by decide) hk
  have lo := (bounds hy).2
  have hi := (bounds hu).1
  omega

theorem cross {x y u v : Nat} (a : 49*x = 61*y) (b : 49*u = 61*v) :
    x*v = u*y := by
  have c := congrArg (fun z => z*v) a
  have d := congrArg (fun z => z*y) b
  change (49*x)*v = (61*y)*v at c
  change (49*u)*y = (61*v)*y at d
  rw [Nat.mul_assoc, Nat.mul_assoc] at c d
  rw [Nat.mul_comm v y] at d
  omega

/-- Two disjoint groups of m solutions yield m² disjoint pairs of
representations. Pick the larger encoded pair in each collision. -/
def Link (k m : Nat) (f : Nat → Nat) (index p : Nat) : Prop :=
  ∃ i j, i < m ∧ j < m ∧ index = m*i+j ∧
    ((p / 4^k = f i ∧ 61*(p % 4^k) = 49*f (m+j)) ∨
     (p / 4^k = f (m+j) ∧ 61*(p % 4^k) = 49*f i))

theorem recover {k m i i' p : Nat} {f : Nat → Nat}
    (inj : ∀ i j, i < 2*m → j < 2*m → f i = f j → i = j)
    (a : Link k m f i p) (b : Link k m f i' p) : i = i' := by
  obtain ⟨r,s,hr,hs,ei,e⟩ := a
  obtain ⟨t,u,ht,hu,ej,h⟩ := b
  rcases e with ⟨e,d⟩ | ⟨e,d⟩ <;> rcases h with ⟨h,c⟩ | ⟨h,c⟩
  · have er := inj r t (by omega) (by omega) (by omega)
    have es := inj (m+s) (m+u) (by omega) (by omega) (by omega)
    have : s = u := by omega
    rw [ei,ej,er,this]
  · have := inj r (m+u) (by omega) (by omega) (by omega)
    omega
  · have := inj (m+s) t (by omega) (by omega) (by omega)
    omega
  · have er := inj r t (by omega) (by omega) (by omega)
    have es := inj (m+s) (m+u) (by omega) (by omega) (by omega)
    have : s = u := by omega
    rw [ei,ej,er,this]

theorem charge {k m M : Nat} {f : Nat → Nat} (hk : 1 ≤ k)
    (valid : ∀ i, i < M → Fits k 0 (f i))
    (inj : ∀ i j, i < M → j < M → f i = f j → i = j)
    (cap : 2*m ≤ M) (a : Nat) (ha : a < m*m) :
    ∃ p, p < size k ∧ loser k p ∧ Link k m f a p := by
  let i := a/m
  let j := a%m
  have hm : 0 < m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ha)
  have hi : i < m := (Nat.div_lt_iff_lt_mul hm).2 ha
  have hj : j < m := Nat.mod_lt a hm
  have e : a = m*i + j := (Nat.div_add_mod a m).symm
  obtain ⟨hx,y,hy,bal⟩ := valid i (by omega)
  obtain ⟨hu,v,hv,bal'⟩ := valid (m+j) (by omega)
  have ex : 49*f i = 61*y := by omega
  have eu : 49*f (m+j) = 61*v := by omega
  have less := separate hk hy hu ex eu
  have less' := separate hk hv hx eu ex
  obtain ⟨b,hb,ep⟩ := makePair hx hv (by omega)
  obtain ⟨c,hc,eq⟩ := makePair hu hy (by omega)
  have prod := ep.trans ((cross ex eu).trans eq.symm)
  obtain ⟨px,py⟩ := digits (x := f i) (bounds hv).1
  obtain ⟨qx,qy⟩ := digits (x := f (m+j)) (bounds hy).1
  have diff : 4^k*f i+v ≠ 4^k*f (m+j)+y := by
    intro same
    rw [same] at px
    have := inj i (m+j) (by omega) (by omega) (px.symm.trans qx)
    omega
  rcases Nat.lt_or_gt_of_ne diff with lt | gt
  · exact ⟨_,c,⟨hc,_,hb,lt,prod⟩,i,j,hi,hj,e,.inr ⟨qx, by rw [qy,ex]⟩⟩
  · exact ⟨_,b,⟨hb,_,hc,gt,prod.symm⟩,i,j,hi,hj,e,.inl ⟨px, by rw [py,eu]⟩⟩

theorem rectangle {k m M : Nat} (hk : 1 ≤ k) (cap : 2*m ≤ M)
    (h : Many M (Fits k 0)) : m*m ≤ loss k := by
  obtain ⟨f,valid,inj⟩ := h
  have countAll (n : Nat) : Knight.count (fun _ => True) n = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Knight.count, if_pos trivial, ih]
  have low := Knight.count_le (fun _ => True) (loser k) (Link k m f)
    (m*m) (size k) (fun a ha _ => charge hk valid inj cap a ha)
    (fun _ _ _ a b => recover (fun i j hi hj => inj i j (by omega) (by omega)) a b)
  rw [countAll] at low
  exact Nat.le_trans low (loss_covers k)

theorem loss_lower_bound (r : Nat) : 4 * 9^r ≤ 4^r * loss (16+r) := by
  let M := paths (16+r) .s0
  let m := M / 2
  have h : 3^r * 5 ≤ 2^r * M := growth r .s0
  have cap : 2*m ≤ M := by unfold m; omega
  have lim : M ≤ 2*m + 1 := by unfold m; omega
  have a := Nat.mul_le_mul_left (2^r) lim
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2^r) 2] at a
  have b : 2^r ≤ 3^r := Nat.pow_le_pow_left (by decide) r
  have lower : 2*3^r ≤ 2^r*m := by omega
  have count : m*m ≤ loss (16+r) := rectangle (by omega) cap (realizable (16+r) .s0)
  have sq := Nat.mul_le_mul lower lower
  rw [Nat.mul_mul_mul_comm 2 (3^r) 2 (3^r), Nat.mul_mul_mul_comm (2^r) m (2^r) m,
    ← Nat.mul_pow, ← Nat.mul_pow] at sq
  exact Nat.le_trans sq (Nat.mul_le_mul_left _ count)

end Collision

#print axioms Collision.loss_lower_bound
