import UCount
import Asymptotic

/-!
Comparison in both directions. The three observables have the same
growth on the exponential scale, even along subsequences with zeros.

A choice of one pair per distinct product leaves exactly L pairs.
Every ambiguous pair is either one of these or the chosen pair of one
of their products. To encode a collision, record one discarded pair
and the larger factor of the other pair, a divisor of the product.
-/

namespace DP.Gen

namespace Comparison

private theorem list_codes {α : Type} (l : List α) (fallback : α) :
    Codes (fun x => x ∈ l) l.length := by
  let g (i : Nat) := l[i]?.getD fallback
  refine coded_image (interval_codes l.length) g ?_
  intro x hx
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i,hi, by simp [g, List.getElem?_eq_getElem hi, he]⟩

private theorem split_length {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases h : p a <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true,
      if_true, Bool.false_eq_true, if_false, List.length_cons] <;> omega

/-- One distinguished pair per product. The existential set S consists
of all discarded pairs. At least one endpoint of each conflict lies in S. -/
theorem partition (l : List (Nat × Nat)) (hd : l.Nodup) :
    loss l ≤ ambiguous l ∧ ambiguous l ≤ 2 * loss l ∧
    ∃ S : Nat × Nat → Prop, Codes S (loss l) ∧
      (∀ a, S a → a ∈ l) ∧
      ∀ a ∈ l, ∀ b ∈ l, a ≠ b → repProduct a = repProduct b → S a ∨ S b := by
  classical
  have pick (z : Nat) : ∃ a : Nat × Nat, z ∈ distinctProducts l →
      a ∈ l ∧ repProduct a = z := by
    by_cases hz : z ∈ distinctProducts l
    · obtain ⟨a,ha,hz⟩ := mem_distinctProducts.mp hz
      exact ⟨a, fun _ => ⟨ha,hz⟩⟩
    exact ⟨(0,0), fun h => (hz h).elim⟩
  let g (z) := Classical.choose (pick z)
  have hg (z) (hz : z ∈ distinctProducts l) : g z ∈ l ∧ repProduct (g z) = z :=
    Classical.choose_spec (pick z) hz
  let p := fun a => decide (a = g (repProduct a))
  let D := l.filter (fun a => !(p a))
  let K := l.filter p
  let S := fun a => a ∈ D
  have ks (a) : a ∈ K ↔ a ∈ l ∧ a = g (repProduct a) := by
    simp only [K,p,List.mem_filter,decide_eq_true_eq]
  have ds (a) : S a ↔ a ∈ l ∧ a ≠ g (repProduct a) := by
    simp [S,D,p,List.mem_filter]
  have hn : (K.map repProduct).Nodup := by
    apply List.pairwise_map.mpr
    have nd : K.Nodup := hd.sublist List.filter_sublist
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb hne he
    exact hne (((ks a).mp ha).2.trans ((congrArg g he).trans ((ks b).mp hb).2.symm))
  have hs : K.map repProduct ⊆ distinctProducts l := by
    intro z hz
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp hz
    exact mem_distinctProducts.mpr ⟨a,((ks a).mp ha).1,eq⟩
  have hr : distinctProducts l ⊆ K.map repProduct := by
    intro z hz
    obtain ⟨h,e⟩ := hg z hz
    exact List.mem_map.mpr ⟨g z,(ks _).mpr ⟨h,by rw [e]⟩,e⟩
  have eq : D.length = loss l := by
    have h := nodup_length_le_subset hn hs
    have h' := nodup_length_le_subset (distinctProducts_nodup l) hr
    rw [List.length_map] at h h'
    have h0 : K.length + D.length = l.length := split_length p l
    unfold loss
    omega
  have code : Codes S (loss l) := by
    rw [← eq]
    exact list_codes D (0,0)
  have endpoint : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → repProduct a = repProduct b →
      S a ∨ S b := by
    intro a ha b hb hne he
    by_cases h : a = g (repProduct a)
    · apply Or.inr
      exact (ds b).mpr ⟨hb, fun hh => hne (h.trans ((congrArg g he).trans hh.symm))⟩
    · exact Or.inl ((ds a).mpr ⟨ha,h⟩)
  let A := l.filter (hasAlternative l)
  have AS : Codes (fun a => a ∈ A) (2 * loss l) := by
    let choose := fun (i : Nat) (a : Nat × Nat) => if i=0 then a else g (repProduct a)
    let F (i : Nat) (a : Nat × Nat) := ∃ x, S x ∧ choose i x = a
    refine codes_union (F:=F) (interval_codes 2)
      (fun i _ => coded_image code (choose i) (fun _ h => h)) ?_
    intro a ha
    obtain ⟨hh,h⟩ := List.mem_filter.mp ha
    obtain ⟨b,hb,hne,he⟩ := hasAlternative_iff.mp h
    by_cases hd' : a = g (repProduct a)
    · have hsb := (endpoint a hh b hb hne he).resolve_left
        (fun hsa => ((ds a).mp hsa).2 hd')
      refine ⟨1,by decide,b,hsb,?_⟩
      exact (congrArg g he.symm).trans hd'.symm
    · exact ⟨0,by decide,a,(ds a).mpr ⟨hh,hd'⟩,rfl⟩
  have DL : Codes (fun a => a ∈ D) A.length := by
    refine coded_image (list_codes A (0,0)) id ?_
    intro x hx
    obtain ⟨hl,ne⟩ := (ds x).mp hx
    obtain ⟨ha,eqp⟩ := hg _ (mem_distinctProducts.mpr ⟨x,hl,rfl⟩)
    exact ⟨x,List.mem_filter.mpr ⟨hl,hasAlternative_iff.mpr ⟨_,ha,ne,eqp.symm⟩⟩,rfl⟩
  refine ⟨?_,length_le_codes AS (hd.sublist List.filter_sublist) (fun _ h => h),
    S,code,fun a h => ((ds a).mp h).1,endpoint⟩
  rw [← eq]
  exact length_le_codes DL (hd.sublist List.filter_sublist) (fun _ h => h)

/-- A discarded pair a and the larger factor x of any alternative
representation determine the whole sorted quadruple, including its order. -/
private def recover (a : Nat × Nat) (x : Nat) : Nat × Nat × Nat × Nat :=
  if x < a.1 then (a.1,x,repProduct a/x,a.2)
  else (x,a.1,a.2,repProduct a/x)

theorem by_divisors {b d e k T : Nat}
    (hk : 0 < k) (hb : 2 ≤ b) (hd : d < e) (he : e < b)
    (divs : ∀ a ∈ pairs b d e k, Codes (fun x => x ∣ repProduct a) T) :
    collisionCount b d e k ≤ loss (pairs b d e k) * T := by
  obtain ⟨_,_,S,code,hS,ep⟩ := partition (pairs b d e k) (pairs_nodup b hd he k)
  apply count_le_codes hk hb hd he
  let F (a : Nat × Nat) (r : Nat × Nat × Nat × Nat) :=
    ∃ x, x ∣ repProduct a ∧ recover a x = r
  refine codes_union (F:=F) code
    (fun a ha => coded_image (divs a (hS a ha)) (recover a) (fun _ h => h)) ?_
  rintro ⟨x,u,v,w⟩ ⟨hx,hu,hv,hw,hwv,hvu,hux,eq⟩
  change w < v at hwv
  change v ≤ u at hvu
  change u < x at hux
  change x * w = u * v at eq
  have ha := (mem_pairs (x:=x) (y:=w) hk hb hd he).mpr ⟨hx,hw,by omega⟩
  have hc := (mem_pairs (x:=u) (y:=v) hk hb hd he).mpr ⟨hu,hv,hvu⟩
  rcases ep (x,w) ha (u,v) hc (by intro h; exact Nat.ne_of_gt hux (congrArg Prod.fst h)) eq
    with h | h
  · have hp : 0 < u := positive_input hb hu
    refine ⟨(x,w),h,u,⟨v,eq⟩,?_⟩
    simp only [recover, repProduct, if_pos hux, eq, Nat.mul_div_cancel_left _ hp]
  · have hp : 0 < x := positive_input hb hx
    refine ⟨(u,v),h,x,⟨w,eq.symm⟩,?_⟩
    simp only [recover, repProduct, if_neg (by omega : ¬x < u), ← eq, Nat.mul_div_cancel_left _ hp]

end Comparison

/-- Uniform in the base, alphabet and positive word length. -/
theorem comparison_power (D : Nat) (hD : 0 < D) :
    ∃ C : Nat, ∀ b d e k : Nat, 0 < k → 2 ≤ b → d < e → e < b →
      ∃ T : Nat, T^D ≤ C*(b*b)^k ∧
        collisionCount b d e k ≤ loss (pairs b d e k) * T := by
  obtain ⟨C,h⟩ := divisor_bound D
  refine ⟨C,?_⟩
  intro b d e k hk hb hd he
  obtain ⟨T,ht,hm⟩ := cap (fun t => t^D ≤ C*(b*b)^k) (by simp [Nat.zero_pow hD])
    (C*(b*b)^k) (by
      intro t ht
      by_cases hp : 0 < t
      · exact Nat.le_trans (by simpa using Nat.pow_le_pow_right hp (show 1 ≤ D by omega)) ht
      · omega)
  refine ⟨T,ht,Comparison.by_divisors hk hb hd he ?_⟩
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx,hy,_⟩ := (mem_pairs hk hb hd he).mp hxy
  have hn := Nat.mul_pos (positive_input hb hx) (positive_input hb hy)
  have hl : x*y ≤ (b*b)^k := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.le_of_lt hx.2.1) (Nat.le_of_lt hy.2.1)
  obtain ⟨t,tb,tc⟩ := h (x*y) hn
  exact codes_le (M:=t) tc (hm t (Nat.le_trans tb (Nat.mul_le_mul_left _ hl)))

/-- Uniform two-sided comparison at any prescribed slightly exponential
scale. This implies equality of the limsup and liminf of the kth roots.
It requires no positivity assumption on either sequence. -/
def SameRate (f g : Nat → Nat) : Prop :=
  ∀ u v : Nat, v < u → ∀ A : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k →
    A * f k * v^k ≤ g k * u^k ∧ A * g k * v^k ≤ f k * u^k

namespace Comparison

theorem bernoulli_step (x y : Nat) (h : x < y) (n : Nat) :
    (x+n) * x^n ≤ x*y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (x+(n+1)) * x^(n+1) = ((x+n)*x + x) * x^n := by
        rw [← Nat.add_assoc, Nat.pow_succ', ← Nat.add_one_mul, Nat.mul_assoc]
      _ ≤ ((x+n)*x + (x+n))*x^n := Nat.mul_le_mul_right _ (by omega)
      _ = ((x+n)*x^n)*(x+1) := by rw [← Nat.mul_succ, Nat.succ_eq_add_one]; ac_rfl
      _ ≤ x*y^n*y := Nat.mul_le_mul ih h
      _ = x*y^(n+1) := by rw [Nat.pow_succ,Nat.mul_assoc]

private theorem scaled_gap (x y m : Nat) (h : x < y) :
    ∃ r : Nat, 0 < r ∧ m*x^r ≤ y^r := by
  by_cases z : x=0
  · exact ⟨1,by decide,by simp [z]⟩
  refine ⟨m*x+1,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left (c:=x) _ (by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm x m]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (bernoulli_step x y h _)

end Comparison

/-- The strongest of the three upper counts differs from the weakest
by at most a subexponential factor at each positive length. -/
theorem comparison_max {b d e : Nat} (hb : 2 ≤ b) (hd : d < e) (he : e < b)
    (u v : Nat) (h : v < u) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * max (collisionCount b d e k) (ambiguous (pairs b d e k)) * v^k ≤
        loss (pairs b d e k) * u^k := by
  obtain ⟨r,hr,hgap⟩ := Comparison.scaled_gap v u (2 * (b*b)) h
  obtain ⟨C,hC⟩ := comparison_power r hr
  obtain ⟨K,hK⟩ := geometric_absorption (A*2) C (b*b) 0 1 v u r hr hgap
  refine ⟨K+1,?_⟩
  intro k hk
  obtain ⟨T,ht,hbnd⟩ := hC b d e k (by omega) hb hd he
  have hm := ambiguous_le_count (by omega : 0 < k) hb hd he
  have hs : max (collisionCount b d e k) (ambiguous (pairs b d e k)) ≤
      2 * (loss (pairs b d e k) * T) := by omega
  have ha := hK k T (by omega) (by rwa [Nat.one_mul])
  rw [Nat.pow_zero,Nat.mul_one,Nat.pow_one] at ha
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A hs))
    (by rw [show A * (2 * (loss (pairs b d e k) * T)) * v^k =
                 loss (pairs b d e k) * (A * 2 * T * v^k) by ac_rfl]
        exact Nat.mul_le_mul_left _ ha)

/-- Collision counts, excess representations and numbers of ambiguous
pairs all give exactly the same exponential growth, including on any
unbounded subsequence of lengths. -/
theorem same_rates {b d e : Nat} (hb : 2 ≤ b) (hd : d < e) (he : e < b) :
    let C := collisionCount b d e
    let L := fun k => loss (pairs b d e k)
    let M := fun k => ambiguous (pairs b d e k)
    SameRate C L ∧ SameRate C M ∧ SameRate L M := by
  let L := fun k => loss (pairs b d e k)
  let M := fun k => ambiguous (pairs b d e k)
  let C := collisionCount b d e
  have lc : ∀ k, 0 < k → L k ≤ C k := fun k hk => loss_le_count hk hb hd he
  have lm : ∀ k, 0 < k → L k ≤ M k :=
    fun k _ => (Comparison.partition (pairs b d e k) (pairs_nodup b hd he k)).1
  let inside (f : Nat → Nat) := ∀ k, 0 < k → L k ≤ f k ∧ f k ≤ max (C k) (M k)
  have both (f g : Nat → Nat) (hf : inside f) (hg : inside g) : SameRate f g := by
    intro u v h A
    obtain ⟨K,hK⟩ := comparison_max hb hd he u v h A
    refine ⟨K+1,?_⟩
    intro k hk
    have hu := hK k (by omega)
    have h1 := hf k (by omega)
    have h2 := hg k (by omega)
    constructor
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1.2))
        (Nat.le_trans hu (Nat.mul_le_mul_right _ h2.1))
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2.2))
        (Nat.le_trans hu (Nat.mul_le_mul_right _ h1.1))
  have lc' : inside C := fun k hk => ⟨lc k hk,Nat.le_max_left _ _⟩
  have lm' : inside M := fun k hk => ⟨lm k hk,Nat.le_max_right _ _⟩
  have ll' : inside L := fun k hk => ⟨Nat.le_refl _,Nat.le_trans (lc k hk) (Nat.le_max_left _ _)⟩
  exact ⟨both _ _ lc' ll',both _ _ lc' lm',both _ _ ll' lm'⟩

end DP.Gen
