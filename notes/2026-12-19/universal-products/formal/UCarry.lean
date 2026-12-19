import UCount

/-!
The base-four collision rate from below. The first transfer graph
and digit-loading lemmas are adapted from this project's earlier
formal/Collision.lean. The polynomial certificate and the injection
into the direct count of collisions are independent of that build.
-/

namespace DP.Gen.Rate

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

theorem valid {k x : Nat} (hk : 0 < k) (w : Word k x) : Allowed 4 2 3 k x := by
  induction w with
  | nil => omega
  | @put n v d h hd ih =>
    cases n with
    | zero =>
      have : v = 0 := by have l := (bounds h).1; simp at l; omega
      subst v
      rcases hd with rfl | rfl <;> unfold Allowed <;> simp [Nat.forall_lt_succ_right]
    | succ n =>
      apply (allowed_step (by omega) (by decide : 0 < 4)).2
      rw [show (4*v+d)/4=v by omega]
      exact ⟨ih (by omega),by omega⟩

/-- An orientation where i and j index disjoint groups of solutions.
The two largest words recover the indices. -/
def Link (m : Nat) (f : Nat → Nat) (r : Nat × Nat × Nat × Nat) (a : Nat) : Prop :=
  ∃ i j, i < m ∧ j < m ∧ a=m*i+j ∧
   ((r.1=f i ∧ r.2.1=f (m+j)) ∨ (r.2.1=f i ∧ r.1=f (m+j)))

theorem recover {m a b : Nat} {f : Nat → Nat} {r : Nat × Nat × Nat × Nat}
    (inj : ∀ i j, i < 2*m → j < 2*m → f i = f j → i = j)
    (u : Link m f r a) (v : Link m f r b) : a = b := by
  obtain ⟨i,j,hi,hj,ha,e⟩ := u
  obtain ⟨l,t,hl,ht,hb,g⟩ := v
  rcases e with ⟨e,d⟩ | ⟨e,d⟩ <;> rcases g with ⟨g,c⟩ | ⟨g,c⟩
  · have := inj i l (by omega) (by omega) (by omega)
    have := inj (m+j) (m+t) (by omega) (by omega) (by omega)
    rw [ha,hb,show i=l by omega,show j=t by omega]
  · have := inj i (m+t) (by omega) (by omega) (by omega)
    omega
  · have := inj i (m+t) (by omega) (by omega) (by omega)
    omega
  · have := inj i l (by omega) (by omega) (by omega)
    have := inj (m+j) (m+t) (by omega) (by omega) (by omega)
    rw [ha,hb,show i=l by omega,show j=t by omega]

theorem charge {k m M : Nat} {f : Nat → Nat} (hk : 1 ≤ k)
    (val : ∀ i, i < M → Fits k 0 (f i))
    (inj : ∀ i j, i < M → j < M → f i = f j → i = j)
    (cap : 2*m ≤ M) (a : Nat) (ha : a < m*m) :
    ∃ r, Collision 4 2 3 k r ∧ Link m f r a := by
  let i := a/m
  let j := a%m
  have hm : 0 < m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ha)
  have hi : i < m := (Nat.div_lt_iff_lt_mul hm).2 ha
  have hj : j < m := Nat.mod_lt a hm
  have e : a = m*i + j := (Nat.div_add_mod a m).symm
  obtain ⟨hx,y,hy,bal⟩ := val i (by omega)
  obtain ⟨hu,v,hv,bal'⟩ := val (m+j) (by omega)
  have ex : 49*f i = 61*y := by omega
  have eu : 49*f (m+j) = 61*v := by omega
  have c := cross ex eu
  have hl := separate hk hy hx ex ex
  have hr := separate hk hv hu eu eu
  have diff : f i ≠ f (m+j) := fun h => by
    have := inj i (m+j) (by omega) (by omega) h
    omega
  rcases Nat.lt_or_gt_of_ne diff with h | h
  · exact ⟨(f (m+j),f i,v,y),
      ⟨valid hk hu,valid hk hx,valid hk hv,valid hk hy,by dsimp; omega,
        Nat.le_of_lt (separate hk hy hu ex eu),h,c.symm⟩,
       i,j,hi,hj,e,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨(f i,f (m+j),y,v),
      ⟨valid hk hx,valid hk hu,valid hk hy,valid hk hv,by dsimp; omega,
        Nat.le_of_lt (separate hk hv hx eu ex),h,c⟩,
       i,j,hi,hj,e,.inl ⟨rfl,rfl⟩⟩

theorem rectangle {k m M : Nat} (hk : 1 ≤ k) (cap : 2*m ≤ M)
    (h : Many M (Fits k 0)) : m*m ≤ collisionCount 4 2 3 k := by
  classical
  obtain ⟨f,val,inj⟩ := h
  have ex (r : Nat × Nat × Nat × Nat) : ∃ a : Nat, ∀ b, Link m f r b → a=b := by
    by_cases hz : ∃ b, Link m f r b
    · obtain ⟨b,hb⟩ := hz
      exact ⟨b,fun _ hb' => recover (fun i j hi hj => inj i j (by omega) (by omega)) hb hb'⟩
    · exact ⟨0,fun b hb => (hz ⟨b,hb⟩).elim⟩
  have co : Codes (fun a => a < m*m) (collisionCount 4 2 3 k) := by
    refine coded_image (codes_count hk (by decide) (by decide) (by decide))
      (fun r => Classical.choose (ex r)) ?_
    intro a ha
    obtain ⟨r,hr,hl⟩ := charge hk val inj cap a ha
    exact ⟨r,hr,Classical.choose_spec (ex r) a hl⟩
  simpa only [List.length_range] using
    length_le_codes co (List.nodup_range (n:=m*m)) (fun _ h => List.mem_range.mp h)


end DP.Gen.Rate
