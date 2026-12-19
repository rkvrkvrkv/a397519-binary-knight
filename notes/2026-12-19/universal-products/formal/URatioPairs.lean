import UCount

/-!
For a fixed ratio p/q > 1, every unordered pair of different solutions
of q*x = p*y yields one collision. Conversely a collision (a,b,c,d)
with a/b or a/c equal to p/q comes from exactly one such pair.
The two tests may both hold (b=c), so the slice is defined by a union.
No coprimality assumption is needed.
-/

namespace DP.Gen.RatioPairs

private def strictTable : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (PairList.sorted x) ++ strictTable xs

private theorem strict_sublist (xs : List Nat) :
    (strictTable xs).Sublist (PairList.table xs) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    rw [strictTable, PairList.table]
    exact ((List.sublist_cons_self x xs).map _).append ih

private theorem strict_length (xs : List Nat) :
    (strictTable xs).length = xs.length * (xs.length-1) / 2 := by
  suffices 2 * (strictTable xs).length = xs.length * (xs.length-1) by omega
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [strictTable, List.length_append, List.length_map, List.length_cons,
      Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.mul_add, ih]
    rw [Nat.mul_sub, Nat.mul_one]
    have h : xs.length ≤ xs.length * xs.length := by
      cases xs with
      | nil => decide
      | cons => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega

private theorem strict_mem {xs : List Nat} (hn : xs.Nodup) {x y : Nat} :
    (x,y) ∈ strictTable xs ↔ x ∈ xs ∧ y ∈ xs ∧ y < x := by
  induction xs with
  | nil => simp [strictTable]
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp hn
    rw [strictTable, List.mem_append, List.mem_map, ih hxs,
      List.mem_cons, List.mem_cons]
    constructor
    · rintro (⟨b,hb,eq⟩ | ⟨hx,hy,hxy⟩)
      · have : a ≠ b := fun he => ha (he.symm ▸ hb)
        simp only [PairList.sorted, Prod.mk.injEq] at eq
        rcases Nat.lt_or_gt_of_ne this with h|h
        · exact ⟨.inr (by rwa [show x=b by omega]),.inl (by omega),by omega⟩
        · exact ⟨.inl (by omega),.inr (by rwa [show y=b by omega]),by omega⟩
      · exact ⟨.inr hx,.inr hy,hxy⟩
    · rintro ⟨hx,hy,hxy⟩
      rcases hx with rfl | hx
      · exact .inl ⟨y,hy.resolve_left (by omega),by simp only [PairList.sorted,Prod.mk.injEq]; omega⟩
      rcases hy with rfl | hy
      · exact .inl ⟨x,hx,by simp only [PairList.sorted,Prod.mk.injEq]; omega⟩
      exact .inr ⟨hx,hy,hxy⟩

private def cross (p q : Nat) (z : Nat × Nat) :=
  (z.1, max z.2 (q*z.1/p), min z.2 (q*z.1/p), q*z.2/p)

private theorem cross_inj {p q : Nat} {s t : Nat × Nat} (h : cross p q s = cross p q t) :
    s = t := by
  simp only [cross, Prod.mk.injEq] at h
  refine Prod.ext h.1 ?_
  rw [h.1] at h
  omega

variable {b d e k p q : Nat}

def supports (p q : Nat) (r : Nat × Nat × Nat × Nat) : Bool :=
  decide (q*r.1 = p*r.2.1 ∨ q*r.1 = p*r.2.2.1)

/-- Count each collision with the given ratio on either side once. -/
def slice (b d e p q k : Nat) :=
  (collisions b d e k).filter (supports p q)

def Solution (b d e p q k : Nat) (z : Nat × Nat) : Prop :=
  Allowed b d e k z.1 ∧ Allowed b d e k z.2 ∧ q*z.1 = p*z.2

private theorem left_nodup {xs : List (Nat × Nat)} (hn : xs.Nodup)
    (hp : 0 < p) (h : ∀ z ∈ xs, Solution b d e p q k z) :
    (xs.map Prod.fst).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ hn
  intro x y hx hy ne eq
  have E := (h x hx).2.2
  rw [eq, (h y hy).2.2] at E
  exact ne (Prod.ext eq (Nat.mul_left_cancel hp E.symm))

private theorem cross_mem {x y u v : Nat} (hk : 0 < k) (hb : 3 ≤ b) (hd : d < e)
    (he : e < b) (hq : 0 < q) (hl : q < p)
    (h : Solution b d e p q k (x,y)) (h' : Solution b d e p q k (u,v))
    (hu : u < x) : cross p q (x,u) ∈ slice b d e p q k := by
  obtain ⟨hx,hy,ex⟩ := h
  obtain ⟨hw,hv,eu⟩ := h'
  change q*x=p*y at ex
  change q*u=p*v at eu
  have hp : 0 < p := by omega
  have xy : y < x := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hl (positive_input (Nat.le_trans (by decide : 2 ≤ 3) hb) hy)) ex.symm)
  have uv : v < u := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hl (positive_input (Nat.le_trans (by decide : 2 ≤ 3) hb) hv)) eu.symm)
  have vy : v < y := Nat.lt_of_mul_lt_mul_left (a:=p) (by
    rw [← ex, ← eu]
    exact Nat.mul_lt_mul_of_pos_left hu hq)
  have eq : x*v = u*y := by
    apply Nat.mul_left_cancel hq
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ex, eu, Nat.mul_right_comm]
  simp only [slice, List.mem_filter, mem_collisions hk (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he, supports,
    decide_eq_true_eq, cross, Nat.div_eq_of_eq_mul_right hp ex,
    Nat.div_eq_of_eq_mul_right hp eu]
  rcases Nat.le_total u y with h|h
  · rw [Nat.max_eq_right h,Nat.min_eq_left h]
    exact ⟨⟨hx,hy,hw,hv,uv,h,xy,eq.trans (Nat.mul_comm _ _)⟩,.inl ex⟩
  · rw [Nat.max_eq_left h,Nat.min_eq_right h]
    exact ⟨⟨hx,hw,hy,hv,vy,h,hu,eq⟩,.inr ex⟩

private def images (p q : Nat) (xs : List (Nat × Nat)) :=
  (strictTable (xs.map Prod.fst)).map (cross p q)

private theorem images_length (p q : Nat) (xs : List (Nat × Nat)) :
    (images p q xs).length = xs.length * (xs.length-1) / 2 := by
  rw [images,List.length_map,strict_length,List.length_map]

private theorem images_nodup {xs : List (Nat × Nat)} (hn : xs.Nodup)
    (hp : 0 < p) (h : ∀ z ∈ xs, Solution b d e p q k z) :
    (images p q xs).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ ((PairList.table_nodup (left_nodup hn hp h)).sublist (strict_sublist _))
  exact fun ne eq => ne (cross_inj eq)

private theorem images_subset (hk : 0 < k) (hb : 3 ≤ b) (hd : d < e)
    (he : e < b) (hq : 0 < q) (hl : q < p)
    {xs : List (Nat × Nat)} (hn : xs.Nodup)
    (h : ∀ z ∈ xs, Solution b d e p q k z) :
    images p q xs ⊆ slice b d e p q k := by
  intro r hr
  obtain ⟨⟨x,u⟩,ht,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hx,hu,hlt⟩ := (strict_mem (left_nodup hn (by omega) h)).mp ht
  obtain ⟨⟨a,y⟩,hay,ex⟩ := List.mem_map.mp hx
  obtain ⟨⟨c,v⟩,hcv,eu⟩ := List.mem_map.mp hu
  subst x u
  exact cross_mem hk hb hd he hq hl (h _ hay) (h _ hcv) hlt

theorem length_le {α : Type} [Inhabited α] {xs ys : List α}
    (hn : xs.Nodup) (hs : xs ⊆ ys) : xs.length ≤ ys.length := by
  let g (i : Nat) := ys[i]?.getD default
  have hc : Codes (fun p => p ∈ ys) ys.length := by
    refine coded_image (interval_codes ys.length) g ?_
    intro p hp
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
    exact ⟨i,hi,by simp [g,List.getElem?_eq_getElem hi,he]⟩
  exact length_le_codes hc hn (fun _ hm => hs hm)

/-- Any duplicate-free collection of solutions gives this many distinct
collisions with the specified ratio. -/
theorem le_slice (hk : 0 < k) (hb : 3 ≤ b) (hd : d < e)
    (he : e < b) (hq : 0 < q) (hl : q < p)
    {xs : List (Nat × Nat)} (hn : xs.Nodup)
    (h : ∀ z ∈ xs, Solution b d e p q k z) :
    xs.length * (xs.length-1) / 2 ≤ (slice b d e p q k).length := by
  rw [← images_length p q]
  exact length_le (images_nodup hn (by omega) h) (images_subset hk hb hd he hq hl hn h)

theorem slice_le (b d e p q k : Nat) :
    (slice b d e p q k).length ≤ collisionCount b d e k :=
  List.Sublist.length_le List.filter_sublist

theorem le_count (hk : 0 < k) (hb : 3 ≤ b) (hd : d < e)
    (he : e < b) (hq : 0 < q) (hl : q < p)
    {xs : List (Nat × Nat)} (hn : xs.Nodup)
    (h : ∀ z ∈ xs, Solution b d e p q k z) :
    xs.length * (xs.length-1) / 2 ≤ collisionCount b d e k :=
  Nat.le_trans (le_slice hk hb hd he hq hl hn h) (slice_le _ _ _ _ _ _)

private theorem recover {x y u v : Nat} (hb : 3 ≤ b) (hp : 0 < p)
    {xs : List (Nat × Nat)} (hn : xs.Nodup)
    (h : ∀ z ∈ xs, Solution b d e p q k z) (hc : ∀ z, Solution b d e p q k z → z ∈ xs)
    (hx : Allowed b d e k x) (hy : Allowed b d e k y)
    (hu : Allowed b d e k u) (hv : Allowed b d e k v)
    (hlt : u < x) (hm : x*v = u*y) (ht : q*x = p*y) :
    (x,max u y,min u y,v) ∈ images p q xs := by
  have hw : q*u = p*v := by
    apply Nat.mul_left_cancel (positive_input (Nat.le_trans (by decide : 2 ≤ 3) hb) hx)
    rw [Nat.mul_left_comm x p, hm, Nat.mul_left_comm p u, ← ht]
    ac_rfl
  have hx' := hc (x,y) ⟨hx,hy,ht⟩
  have hu' := hc (u,v) ⟨hu,hv,hw⟩
  refine List.mem_map.mpr ⟨(x,u), (strict_mem (left_nodup hn hp h)).mpr
    ⟨List.mem_map.mpr ⟨_,hx',rfl⟩,List.mem_map.mpr ⟨_,hu',rfl⟩,hlt⟩,?_⟩
  simp only [cross,Nat.div_eq_of_eq_mul_right hp ht,Nat.div_eq_of_eq_mul_right hp hw]

/-- With all solutions present, the lower bound is the exact slice size. -/
theorem eq_slice (hk : 0 < k) (hb : 3 ≤ b) (hd : d < e)
    (he : e < b) (hq : 0 < q) (hl : q < p)
    {xs : List (Nat × Nat)} (hn : xs.Nodup)
    (h : ∀ z ∈ xs, Solution b d e p q k z) (hc : ∀ z, Solution b d e p q k z → z ∈ xs) :
    (slice b d e p q k).length = xs.length * (xs.length-1) / 2 := by
  refine Nat.le_antisymm ?_ (le_slice hk hb hd he hq hl hn h)
  rw [← images_length p q]
  apply length_le ((collisions_nodup b hd he k).sublist List.filter_sublist)
  rintro ⟨x,u,y,v⟩ hr
  obtain ⟨hr,ht⟩ := List.mem_filter.mp hr
  obtain ⟨hx,hu,hy,hv,_,hmy,hlt,hm⟩ := (mem_collisions hk (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he).mp hr
  simp only [supports, decide_eq_true_eq] at ht
  change x*v = u*y at hm
  change y ≤ u at hmy
  change u < x at hlt
  rcases ht with ht|ht
  · rw [Nat.mul_comm u y] at hm
    simpa only [Nat.max_eq_right hmy, Nat.min_eq_left hmy] using
      recover hb (by omega) hn h hc hx hu hy hv (by dsimp; omega) hm ht
  · simpa only [Nat.max_eq_left hmy, Nat.min_eq_right hmy] using
      recover hb (by omega) hn h hc hx hy hu hv hlt hm ht

end DP.Gen.RatioPairs
