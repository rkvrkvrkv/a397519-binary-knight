import Prefix
namespace Amplify
variable {α β : Type}

theorem flatten {xs : List α} {f : α → List β} (hx : xs.Nodup)
    (each : ∀ a ∈ xs, (f a).Nodup)
    (apart : ∀ a ∈ xs, ∀ b ∈ xs, ∀ w ∈ f a, w ∈ f b → a=b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨each a (by simp),ih hx.2 (fun x m => each x (by simp [m])) ?_,?_⟩
    · intro u hm v km
      exact apart u (by simp [hm]) v (by simp [km])
    · intro w hw z hz eq
      subst z
      obtain ⟨v,hv,m⟩ := List.mem_flatMap.mp hz
      have q := apart a (by simp) v (by simp [hv]) w hw m
      exact hx.1 (q.symm ▸ hv)

theorem volume {xs : List α} {f : α → List β} {m : Nat}
    (each : ∀ a ∈ xs, m ≤ (f a).length) :
    xs.length*m ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (each a (by simp)) (ih (fun u h => each u (by simp [h])))

/-- One coordinate is the choice in a group of q different sites. -/
def choices (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | s+1 => (List.range q).flatMap (fun x => (choices q s).map (List.cons x))

theorem distinct (q s : Nat) : (choices q s).Nodup := by
  induction s with
  | zero => simp [choices]
  | succ s ih =>
    rw [choices]
    apply flatten List.nodup_range
    · intro x _
      exact List.Pairwise.map (List.cons x) (by intro a b h e; exact h (List.cons.inj e).2) ih
    · intro x _ y _ w h k
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨b,_,e⟩ := List.mem_map.mp k
      exact (List.cons.inj e).1.symm

theorem many (q s : Nat) : q^s ≤ (choices q s).length := by
  induction s with
  | zero => simp [choices]
  | succ s ih =>
    rw [choices,Nat.pow_succ',← List.length_range (n:=q)]
    simpa using (volume (xs:=List.range q) (m:=q^s)
       (f:=fun x => (choices q s).map (List.cons x))
       (by intro a _; rw [List.length_map]; exact ih))

theorem admissible {q s : Nat} {xs : List Nat} (hx : xs ∈ choices q s) :
    xs.length = s ∧ ∀ x ∈ xs, x<q := by
  induction s generalizing xs with
  | zero =>
    simp [choices] at hx
    subst xs; simp
  | succ s ih =>
    rw [choices] at hx
    obtain ⟨x,mm,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨ys,my,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e,good⟩ := ih my
    refine ⟨by simpa using e,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | m
    · exact List.mem_range.mp mm
    · exact good z m

/-- Distinct, decodable families of occupied values force a large union. -/
theorem count {s q m : Nat} {U : List Nat} {F : List Nat → List Nat}
    (each : ∀ a ∈ choices q s, (F a).Nodup)
    (inU : ∀ a ∈ choices q s, F a ⊆ U)
    (decode : ∀ a ∈ choices q s, ∀ b ∈ choices q s, ∀ w ∈ F a, w ∈ F b → a=b)
    (big : ∀ a ∈ choices q s, m ≤ (F a).length) :
    q^s*m ≤ U.length := by
  have nodup := flatten (distinct q s) each decode
  apply Nat.le_trans (Nat.mul_le_mul_right m (many q s))
  apply Nat.le_trans (volume big)
  apply nodup.length_le_of_subset
  intro w h
  obtain ⟨a,ha,hw⟩ := List.mem_flatMap.mp h
  exact inU a ha hw

/-- The extra erasure in (70). k is floor(j/2), e is an allowance
    for boundaries and lower-prefix defects. No numerical evaluation
    at 2^100 is needed by the kernel. -/
theorem flag {s k e : Nat} {U : List Nat} {F : List Nat → List Nat}
    {v : List Nat → Nat}
    (enough : 66*s+e ≤ k)
    (each : ∀ a ∈ choices (2^100) s, (F a).Nodup)
    (inU : ∀ a ∈ choices (2^100) s, F a ⊆ U)
    (decode : ∀ a ∈ choices (2^100) s, ∀ b ∈ choices (2^100) s,
      ∀ w ∈ F a, w ∈ F b → a=b)
    (free : ∀ a ∈ choices (2^100) s,
      2^(k-(2*s+2*v a+e)) ≤ (F a).length)
    (small : U.length < 2^(k+34*s-e)) :
    ∃ a ∈ choices (2^100) s, 32*s ≤ v a := by
  apply Classical.byContradiction
  intro neg
  have lower : ∀ a ∈ choices (2^100) s, 2^(k-(66*s+e)) ≤ (F a).length := by
    intro a ha
    have low : ¬32*s ≤ v a := fun h => neg ⟨a,ha,h⟩
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) (free a ha)
  have bd := count each inU decode lower
  rw [← Nat.pow_mul,← Nat.pow_add,show 100*s+(k-(66*s+e))=k+34*s-e by omega] at bd
  exact Nat.not_lt_of_le bd small

/-- Concrete small case of the combinatorial inequality with unequal fibres. -/
def tiny (a : List Nat) := if a=[0] then [3,4] else [5,6,7]
example : 2^1*2 ≤ [3,4,5,6,7].length := by
  apply count (F:=tiny)
  · simp [choices,List.range_succ,tiny]
  · simp [choices,List.range_succ,tiny,List.subset_def]
  · simp [choices,List.range_succ,tiny]
  · simp [choices,List.range_succ,tiny]

open Knight
def hit (d : Nat) (L : List Nat) : List Nat :=
    L.map (fun x => x-d) ++ L.map (fun x => x+d)

theorem covered (d i j : Nat) (L : List Nat) (mem : i ∈ L) (dist : gap i j=d) :
    j ∈ hit d L := by
  unfold gap at dist
  by_cases le : j ≤ i
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,mem,by omega⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,mem,by omega⟩))

def loss (A V E : List Nat) := hit 1 A ++ hit 2 V ++ E
theorem lossLength (A V E : List Nat) :
    (loss A V E).length=2*A.length+2*V.length+E.length := by
  simp [loss,hit];omega

/-- A piecewise choice of proper parity. E covers boundary columns.
    A is the wrong set after erasure, V is read on the actual next turn. -/
theorem second {a : Nat → Nat} {n k : Nat} {A V E : List Nat} {P : Nat → Prop}
    (greedy : Greedy a)
    (iso : ∀ x ∈ A, Z a n x ∧ ∀ y, gap y x = 1 → ¬Z a n y)
    (first : ∀ y, y<k → ¬P y → Z a n y → y ∈ A)
    (actual : ∀ y, y<k → P y → Z a (n+1) y → y ∈ V)
    (interior : ∀ x, x<k → P x → x ∉ E → ∀ y,
       (gap y x=1 → y<k ∧ ¬P y) ∧ (gap y x=2 → y<k ∧ P y)) :
    ∀ x, x ∈ A ∨ (x<k ∧ P x ∧ x ∉ loss A V E) → Free a (n+2) x := by
  intro x hx
  rcases hx with h|⟨lt,p,ok⟩
  · exact R3.stay greedy (iso x h).1 (iso x h).2
  intro r _ y hy atk
  have nc : x ∉ E := fun e => ok (List.mem_append.mpr (.inr e))
  have i := interior x lt p nc y
  rcases atk with ⟨e,d⟩|⟨e,d⟩
  · have ar : r=n+1 := by omega
    subst r
    have q := i.2 d
    have m := actual y q.1 q.2 hy
    exact ok (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (covered _ _ _ _ m d)))))
  · have ar : r=n := by omega
    subst r
    have q := i.1 d
    have m := first y q.1 q.2 hy
    exact ok (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (covered _ _ _ _ m d)))))

theorem allEarlier {a : Nat → Nat} {n k : Nat} {A V E : List Nat} {P : Nat → Prop}
    (greedy : Greedy a)
    (iso : ∀ x ∈ A, Z a n x ∧ ∀ y, gap y x = 1 → ¬Z a n y)
    (first : ∀ y, y<k → ¬P y → Z a n y → y ∈ A)
    (actual : ∀ y, y<k → P y → Z a (n+1) y → y ∈ V)
    (interior : ∀ x, x<k → P x → x ∉ E → ∀ y,
       (gap y x=1 → y<k ∧ ¬P y) ∧ (gap y x=2 → y<k ∧ P y)) :
    ∀ w, w<a (n+2) →
      (∀ x, ZeroBit w x → x ∈ A ∨ (x<k ∧ P x ∧ x ∉ loss A V E)) →
      ∃ u<n+2, a u=w := by
  intro w lt zero
  exact earlier greedy lt (fun x h => second greedy iso first actual interior x (zero x h))
#print axioms lossLength
#print axioms second
#print axioms allEarlier


/-- Nonempty application using the verified true prefix:
    rows 19,20,21 have values 30,61,26. -/
theorem real : ∃ u<21, shannon u=14 := by
  have x : shannon 19=30 := (RealExample.sound 19 (by decide)).trans (by decide)
  have y : shannon 20=61 := (RealExample.sound 20 (by decide)).trans (by decide)
  have ez : ∀ i, ZeroBit 30 i → i=0 := by
    intro i hi
    have le : i≤4 := hi.1
    have test : ∀ i : Fin 5, ZeroBit 30 i.val → i.val=0 := by unfold ZeroBit;decide
    exact test ⟨i,by omega⟩ hi
  have eq : ∀ i, ZeroBit 61 i → i=1 := by
    intro i hi
    have le : i≤5 := hi.1
    have test : ∀ i : Fin 6, ZeroBit 61 i.val → i.val=1 := by unfold ZeroBit;decide
    exact test ⟨i,by omega⟩ hi
  apply allEarlier (k:=6) (n:=19) (A:=[0]) (V:=[1]) (E:=[4,5])
      (P:=fun j => j%2=1) shannon_greedy _ _ _ _ 14
  · rw [show 19+2=21 by decide,RealExample.example21.1];decide
  · intro j hz
    have hh : ∀ i : Fin 4, ZeroBit 14 i.val → i.val=0 := by unfold ZeroBit;decide
    have le : j≤3 := hz.1
    exact .inl (by simp [show j=0 from hh ⟨j,by omega⟩ hz])
  · intro j hj
    have e : j=0 := by simpa using hj
    subst j;unfold Z;rw [x]
    refine ⟨by unfold ZeroBit;decide,?_⟩
    intro a d ha
    have := ez _ ha;unfold gap at d;omega
  · intro j _ _ zj; unfold Z at zj;rw [x] at zj;simp [ez _ zj]
  · intro j _ _ zj; unfold Z at zj;rw [show 19+1=20 by decide,y] at zj;simp [eq _ zj]
  · intro a ha h1 nm b
    simp at nm;unfold gap;omega
#print axioms real

#print axioms distinct
#print axioms many
#print axioms admissible
#print axioms count
#print axioms flag
end Amplify





