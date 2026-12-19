import Std

/-!
# Fractional covers of a finite channel code by transitive subcodes

A standalone verification of the finite inequalities of the Orbit-Overlap
note (Kirill Romashov research project, December 17, 2026).

A channel row is a table of natural scores. If its sum is B > 0, the
probability of output y given x is W x y / B. All codes are lists in
the order inherited from the list of distinct input words U. The common
denominator of fractional cover weights is D > 0. Threshold s is in
units of 1/B. Clear these denominators before comparing probabilities.
Natural subtraction is exactly the positive part after clearing them.

No theorem about the asymptotic behavior of any channel is assumed here.
-/

namespace Overlap
variable {X Y : Type}

/- Elementary finite-sum algebra, over lists. -/

def total (L : List X) (f : X → Nat) : Nat := (L.map f).sum

@[simp] theorem total_nil (f : X → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : X) (L : List X) (f : X → Nat) :
    total (x::L) f = f x + total L f := by simp [total]

theorem total_congr {L : List X} {f g : X → Nat}
    (h : ∀ x ∈ L, f x = g x) : total L f = total L g :=
  congrArg List.sum (List.map_congr_left h)

theorem total_le {L : List X} {f g : X → Nat}
    (h : ∀ x ∈ L, f x ≤ g x) : total L f ≤ total L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih =>
    rw [total_cons,total_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun z hz => h z (by simp [hz])))

theorem total_const (L : List X) (a : Nat) :
    total L (fun _ => a) = L.length * a := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [total_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem total_add (L : List X) (f g : X → Nat) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [total_cons, ih]; omega

theorem total_scale (L : List X) (a : Nat) (f : X → Nat) :
    total L (fun x => a * f x) = a * total L f := by
  induction L with
  | nil => simp
  | cons x L ih => rw [total_cons, total_cons, ih, Nat.mul_add]

theorem total_right (L : List X) (a : Nat) (f : X → Nat) :
    total L (fun x => f x * a) = total L f * a := by
  simp only [Nat.mul_comm _ a, total_scale]

theorem total_swap (L : List X) (M : List Y) (f : X → Y → Nat) :
    total L (fun x => total M (f x)) =
    total M (fun y => total L (fun x => f x y)) := by
  induction L with
  | nil => simp [total_const]
  | cons x L ih =>
    simp only [total_cons, ih, total_add]

theorem total_reindex {L : List X} {g : X → X} (hg : (L.map g).Perm L)
    (f : X → Nat) : total L (fun x => f (g x)) = total L f := by
  have aux {L M : List X} (h : L.Perm M) : total L f = total M f := by
    induction h with
    | nil => rfl
    | cons x _ ih => rw [total_cons, total_cons, ih]
    | swap x y l => simp only [total_cons]; omega
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  simpa only [total,List.map_map,Function.comp_def] using aux hg

theorem total_sublist {L M : List X} (h : L.Sublist M) (f : X → Nat) :
    total L f ≤ total M f := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => rw [total_cons]; omega
  | cons₂ x _ ih => rw [total_cons,total_cons]; omega

theorem total_excess (L : List X) (f : X → Nat) (s : Nat) :
    total L f - L.length * s ≤ total L (fun x => f x - s) := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [total_cons,List.length_cons,Nat.succ_mul]; omega

theorem total_excess_eq {L : List X} {f : X → Nat} (s : Nat)
    (h : ∀ x ∈ L, ∀ z ∈ L, f x = f z) :
    total L (fun x => f x - s) = total L f - L.length * s := by
  cases L with
  | nil => simp
  | cons x L =>
    have H (g : Nat → Nat) : total (x::L) (fun z => g (f z)) = (x::L).length * g (f x) := by
      rw [← total_const]
      exact total_congr fun z hz => congrArg g (h z hz x (by simp))
    have hf : total (x::L) f = (x::L).length * f x := H id
    rw [H (fun t => t-s), hf, Nat.mul_sub]

/- A common tie multiplier, built from scratch. -/

def scale : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*scale n

theorem scale_pos (n : Nat) : 0 < scale n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem scale_dvd {m n : Nat} (hm : 0 < m) (h : m ≤ n) : m ∣ scale n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scale]
    by_cases he : m = n+1
    · rw [he]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/- Maximum likelihood with uniform tie breaking. -/

def peak (L : List X) (v : X → Nat) : Nat := (L.map v).foldr max 0

@[simp] theorem peak_nil (v : X → Nat) : peak [] v = 0 := rfl
@[simp] theorem peak_cons (x : X) (L : List X) (v : X → Nat) :
    peak (x::L) v = max (v x) (peak L v) := rfl

theorem peak_upper {L : List X} {v : X → Nat} {b : Nat}
    (h : ∀ x ∈ L, v x ≤ b) : peak L v ≤ b := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons x L ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun z hz => h z (by simp [hz]))
    rw [peak_cons]; omega

theorem le_peak {L : List X} {x : X} (v : X → Nat) (hx : x ∈ L) :
    v x ≤ peak L v := by
  induction L with
  | nil => simp at hx
  | cons z L ih =>
    rw [peak_cons]
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; omega
    · have h := ih e; omega

theorem peak_attained {L : List X} (h : L ≠ []) (v : X → Nat) :
    ∃ x ∈ L, v x = peak L v := by
  induction L with
  | nil => exact False.elim (h rfl)
  | cons x L ih =>
    by_cases h₁ : peak L v ≤ v x
    · exact ⟨x, by simp, by rw [peak_cons]; omega⟩
    · obtain ⟨z,hz,he⟩ := ih (by intro eq; simp [eq] at h₁)
      exact ⟨z, by simp [hz], by rw [peak_cons]; omega⟩

theorem peak_le_total (L : List X) (v : X → Nat) : peak L v ≤ total L v := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih => rw [peak_cons, total_cons]; omega

def tally (L : List X) (v : X → Nat) (b : Nat) : Nat :=
  total L (fun x => if v x = b then 1 else 0)

def ties (L : List X) (v : X → Nat) : Nat := tally L v (peak L v)

theorem ties_le (L : List X) (v : X → Nat) : ties L v ≤ L.length := by
  unfold ties tally
  have ht : L.length = total L (fun _ => 1) := by rw [total_const, Nat.mul_one]
  rw [ht]
  exact total_le fun _ _ => by split <;> omega

theorem ties_pos {L : List X} (h : L ≠ []) (v : X → Nat) : 0 < ties L v := by
  obtain ⟨x,hx,he⟩ := peak_attained h v
  have h₁ := le_peak (fun x => if v x = peak L v then 1 else 0) hx
  dsimp only at h₁
  rw [if_pos he] at h₁
  exact Nat.le_trans h₁ (peak_le_total _ _)

/-- The scaled contribution of one output to conditional success. -/
def share (M : Nat) (L : List X) (v : X → Nat) (x : X) : Nat :=
  if v x = peak L v then v x * (M / ties L v) else 0

/-- Removing competitors can only help a word that stays in the code. -/
theorem share_restrict {M : Nat} {O U : List X} (h : O.Sublist U) (v : X → Nat)
    {x : X} (hx : x ∈ O) : share M U v x ≤ share M O v x := by
  unfold share
  by_cases hu : v x = peak U v
  · have hlo := le_peak v hx
    have hhi : peak O v ≤ peak U v := peak_upper fun _ hz => le_peak v (h.subset hz)
    have he : v x = peak O v := by omega
    have ht : ties O v ≤ ties U v := by
      unfold ties tally
      rw [← he, hu]
      exact total_sublist h _
    rw [if_pos hu, if_pos he]
    exact Nat.mul_le_mul_left _ (Nat.div_le_div_left ht (ties_pos (by intro eq; simp [eq] at hx) _))
  · rw [if_neg hu]; exact Nat.zero_le _

theorem share_total {n : Nat} {L : List X} (hl : L.length ≤ n) (v : X → Nat) :
    total L (share (scale n) L v) = scale n * peak L v := by
  by_cases he : L = []
  · simp [he]
  have hd := scale_dvd (ties_pos he v) (Nat.le_trans (ties_le L v) hl)
  let c := peak L v * (scale n / ties L v)
  calc
    _ = total L (fun x => (if v x = peak L v then 1 else 0) * c) := by
      apply total_congr
      intro x _
      unfold share c
      split <;> simp_all only [Nat.one_mul, Nat.zero_mul]
    _ = ties L v * (peak L v * (scale n / ties L v)) := total_right _ _ _
    _ = (scale n / ties L v * ties L v) * peak L v := by ac_rfl
    _ = _ := by rw [Nat.div_mul_cancel hd]

/-- Divide by B times |L| to recover the optimal one-guess success
probability of a uniform input over L, when rows have mass B. -/
def ml (W : X → Y → Nat) (ys : List Y) (L : List X) : Nat :=
  total ys (fun y => peak L (fun x => W x y))

def rho (W : X → Y → Nat) (ys : List Y) (M : Nat) (L : List X) (x : X) : Nat :=
  total ys (fun y => share M L (fun z => W z y) x)

theorem rho_total {W : X → Y → Nat} {ys : List Y} {n : Nat} {L : List X}
    (hl : L.length ≤ n) : total L (rho W ys (scale n) L) = scale n * ml W ys L := by
  unfold rho ml
  rw [total_swap, ← total_scale]
  exact total_congr fun _ _ => share_total hl _

theorem rho_restrict {W : X → Y → Nat} {ys : List Y} {M : Nat} {O U : List X}
    (h : O.Sublist U) {x : X} (hx : x ∈ O) : rho W ys M U x ≤ rho W ys M O x :=
  total_le fun _ _ => share_restrict h _ hx

/-- The probability of correct decoding never exceeds one. -/
theorem ml_bound {W : X → Y → Nat} {ys : List Y} {L : List X} {B : Nat}
    (hn : ∀ x ∈ L, total ys (W x) ≤ B) : ml W ys L ≤ L.length * B := by
  calc
    _ ≤ total ys (fun y => total L (fun x => W x y)) := total_le fun _ _ => peak_le_total _ _
    _ = total L (fun x => total ys (W x)) := (total_swap L ys W).symm
    _ ≤ total L (fun _ => B) := total_le hn
    _ = _ := total_const L _

/- An explicit finite transitivity hypothesis. It may be witnessed
by a different family of transformations on each subcode. -/

def Symmetric (W : X → Y → Nat) (ys : List Y) (L : List X) : Prop :=
  ∀ x ∈ L, ∀ z ∈ L, ∃ (g : X → X) (j : Y → Y),
    g x = z ∧ (L.map g).Perm L ∧ (ys.map j).Perm ys ∧
    ∀ a ∈ L, ∀ y ∈ ys, W (g a) (j y) = W a y

private theorem peak_equiv {L : List X} {g : X → X} {v u : X → Nat}
    (hg : (L.map g).Perm L) (h : ∀ a ∈ L, u (g a) = v a) :
    peak L u = peak L v := by
  apply Nat.le_antisymm
  · apply peak_upper
    intro x hx
    obtain ⟨a,ha,he⟩ := List.mem_map.mp (hg.mem_iff.mpr hx)
    rw [← he,h a ha]
    exact le_peak v ha
  · apply peak_upper
    intro x hx
    rw [← h x hx]
    exact le_peak u (hg.mem_iff.mp (List.mem_map.mpr ⟨x,hx,rfl⟩))

private theorem share_equiv {L : List X} {g : X → X} {v u : X → Nat}
    (hg : (L.map g).Perm L) (h : ∀ a ∈ L, u (g a) = v a) (M : Nat)
    {x : X} (hx : x ∈ L) : share M L u (g x) = share M L v x := by
  have hp := peak_equiv hg h
  have ht : ties L u = ties L v := by
    unfold ties tally
    rw [← total_reindex hg, hp]
    exact total_congr fun a ha => by rw [h a ha]
  unfold share
  rw [h x hx, ht, hp]

theorem rho_constant {W : X → Y → Nat} {ys : List Y} {L : List X}
    (h : Symmetric W ys L) (M : Nat) :
    ∀ x ∈ L, ∀ z ∈ L, rho W ys M L x = rho W ys M L z := by
  intro x hx z hz
  obtain ⟨g,j,hxg,hg,hj,he⟩ := h x hx z hz
  symm
  unfold rho
  rw [← hxg, ← total_reindex hj]
  exact total_congr fun y hy => share_equiv hg (fun a ha => he a ha y hy) M hx

/- Weighted averaging of per-word excess. -/

structure Part (X : Type) where
  words : List X
  weight : Nat
  deriving Repr

variable [DecidableEq X]

def Covers (U : List X) (F : List (Part X)) (D : Nat) : Prop :=
  ∀ x ∈ U, D ≤ total F (fun O => if x ∈ O.words then O.weight else 0)

def Valid (W : X → Y → Nat) (ys : List Y) (U : List X) (F : List (Part X)) : Prop :=
  ∀ O ∈ F, O.words.Sublist U ∧ Symmetric W ys O.words

private theorem total_one {U : List X} (hu : U.Nodup) (x : X) (f : X → Nat) :
    total U (fun z => if z = x then f z else 0) ≤ f x := by
  induction U with
  | nil => simp
  | cons y U ih =>
    obtain ⟨hn,hu'⟩ := List.nodup_cons.mp hu
    rw [total_cons]
    by_cases h : y = x
    · subst y
      have ht : total U (fun z => if z = x then f z else 0) = total U (fun _ => 0) :=
        total_congr fun z hz => if_neg (by intro eq; exact hn (eq ▸ hz))
      simp [ht,total_const]
    · simpa only [if_neg h,Nat.zero_add] using ih hu'

private theorem total_restricted {U : List X} (hu : U.Nodup) (O : List X) (f : X → Nat) :
    total U (fun x => if x ∈ O then f x else 0) ≤ total O f := by
  induction O with
  | nil => simp [total_const]
  | cons y O ih =>
    calc
      _ ≤ total U (fun x => (if x = y then f x else 0) + (if x ∈ O then f x else 0)) := by
        apply total_le
        intro x _
        by_cases e : x = y <;> simp [e]
      _ ≤ _ := by rw [total_add, total_cons]; exact Nat.add_le_add (total_one hu y f) ih

theorem cover_average {U : List X} {F : List (Part X)} {D : Nat}
    (hu : U.Nodup) (hc : Covers U F D) (f : X → Nat) :
    D * total U f ≤ total F (fun O => O.weight * total O.words f) := by
  calc
    _ = total U (fun x => D * f x) := (total_scale U D f).symm
    _ ≤ total U (fun x => total F (fun O => (if x ∈ O.words then O.weight else 0) * f x)) := by
      apply total_le
      intro x hx
      rw [total_right]
      exact Nat.mul_le_mul_right _ (hc x hx)
    _ = total F (fun O => total U (fun x => (if x ∈ O.words then O.weight else 0) * f x)) :=
      total_swap _ _ _
    _ ≤ _ := by
      apply total_le
      intro O _
      have h := Nat.mul_le_mul_left O.weight (total_restricted hu O.words f)
      rw [← total_scale] at h
      refine Nat.le_trans ?_ h
      exact total_le fun x _ => by by_cases hx : x ∈ O.words <;> simp [hx]

section
omit [DecidableEq X]

/-- The gap between summing positive parts and taking the positive
part of a sum. It is the smaller of the two tail areas at the threshold. -/
def gap (L : List X) (f : X → Nat) (s : Nat) : Nat :=
  min (total L (fun x => f x - s)) (total L (fun x => s - f x))

theorem gap_identity (L : List X) (f : X → Nat) (s : Nat) :
    total L (fun x => f x - s) = (total L f - L.length * s) + gap L f s := by
  have bal : total L (fun x => (f x - s) + s) = total L (fun x => (s - f x) + f x) :=
    total_congr fun x _ => by omega
  rw [total_add, total_add, total_const] at bal
  unfold gap
  omega

theorem gap_constant {L : List X} {f : X → Nat} (s : Nat)
    (h : ∀ x ∈ L, ∀ z ∈ L, f x = f z) : gap L f s = 0 := by
  have a := total_excess_eq s h
  have b := gap_identity L f s
  omega

def charge (W : X → Y → Nat) (ys : List Y) (M s : Nat) (L : List X) : Nat :=
  M * (ml W ys L - L.length*s) + gap L (rho W ys M L) (M*s)

theorem charge_eq {W : X → Y → Nat} {ys : List Y} {n : Nat}
    (s : Nat) {L : List X} (hl : L.length ≤ n) :
    charge W ys (scale n) s L = total L (fun x => rho W ys (scale n) L x - scale n*s) := by
  rw [charge, gap_identity, rho_total hl, Nat.mul_sub, Nat.mul_left_comm (scale n) L.length]

end

/-- An inequality for arbitrary overlapping subcodes. The correction
occurs on both sides. Symmetry of the parts is not required. -/
theorem corrected_cover {W : X → Y → Nat} {ys : List Y}
    {U : List X} {F : List (Part X)} {D : Nat}
    (hu : U.Nodup) (hc : Covers U F D)
    (hv : ∀ O ∈ F, O.words.Sublist U) (s : Nat) :
    D * charge W ys (scale U.length) s U ≤ total F
      (fun O => O.weight * charge W ys (scale U.length) s O.words) := by
  rw [charge_eq s (Nat.le_refl _)]
  refine Nat.le_trans (cover_average hu hc _) ?_
  apply total_le
  intro O ho
  rw [charge_eq s (hv O ho).length_le]
  apply Nat.mul_le_mul_left
  exact total_le fun x hx => Nat.sub_le_sub_right (rho_restrict (hv O ho) hx) _

/-- Equation (1) after clearing denominators. The use of a uniform input
over distinct words is represented by Nodup and the single factor |U|.
The theorem also covers zero scores, zero weights and empty subcodes. -/
theorem fractional_cover {W : X → Y → Nat} {ys : List Y}
    {U : List X} {F : List (Part X)} {D : Nat}
    (hu : U.Nodup) (hc : Covers U F D) (hv : Valid W ys U F) (s : Nat) :
    D * (ml W ys U - U.length * s) ≤
      total F (fun O => O.weight * (ml W ys O.words - O.words.length * s)) := by
  let M := scale U.length
  have h := corrected_cover (W:=W) (ys:=ys) hu hc (fun O ho => (hv O ho).1) s
  apply Nat.le_of_mul_le_mul_left _ (scale_pos U.length)
  change M * _ ≤ M * _
  rw [Nat.mul_left_comm M D, ← total_scale]
  refine Nat.le_trans (Nat.mul_le_mul_left D (Nat.le_add_right _ _)) (Nat.le_trans h ?_)
  apply total_le
  intro O ho
  rw [charge, gap_constant _ (rho_constant (hv O ho).2 _), Nat.add_zero, Nat.mul_left_comm M O.weight]
  exact Nat.le_refl _

/-- Only the portions strictly below a size cutoff can contribute once
s / B dominates each of the larger subcode successes. -/
def smallMass (F : List (Part X)) (L : Nat) : Nat :=
  total F (fun O => if O.words.length < L then O.weight * O.words.length else 0)

theorem cutoff_sharp {W : X → Y → Nat} {ys : List Y}
    {U : List X} {F : List (Part X)} {D B L s : Nat}
    (hu : U.Nodup) (hc : Covers U F D) (hv : Valid W ys U F)
    (hn : ∀ x ∈ U, total ys (W x) ≤ B)
    (hlarge : ∀ O ∈ F, L ≤ O.words.length → ml W ys O.words ≤ O.words.length * s) :
    D * (ml W ys U - U.length * s) ≤ smallMass F L * (B-s) := by
  refine Nat.le_trans (fractional_cover hu hc hv s) ?_
  unfold smallMass
  rw [← total_right]
  apply total_le
  intro O ho
  by_cases h : O.words.length < L
  · have hb : ml W ys O.words ≤ O.words.length * B :=
      ml_bound (fun x hx => hn x ((hv O ho).1.subset hx))
    rw [if_pos h, Nat.mul_assoc, Nat.mul_sub O.words.length]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hb _)
  · rw [if_neg h,Nat.zero_mul,Nat.sub_eq_zero_of_le (hlarge O ho (by omega)),Nat.mul_zero]; exact Nat.le_refl _

/-- Equation (2), in its finite cardinality form. -/
theorem cutoff {W : X → Y → Nat} {ys : List Y}
    {U : List X} {F : List (Part X)} {D B L s : Nat}
    (hu : U.Nodup) (hc : Covers U F D) (hv : Valid W ys U F)
    (hn : ∀ x ∈ U, total ys (W x) ≤ B)
    (hlarge : ∀ O ∈ F, L ≤ O.words.length → ml W ys O.words ≤ O.words.length * s) :
    D * ml W ys U ≤ D * (U.length * s) + total F Part.weight * L * B := by
  have h := cutoff_sharp hu hc hv hn hlarge
  have hs : smallMass F L ≤ total F Part.weight * L := by
    unfold smallMass
    rw [← total_right]
    apply total_le
    intro O _
    split
    · exact Nat.mul_le_mul_left _ (by omega)
    · exact Nat.zero_le _
  have ht := Nat.le_trans h (Nat.mul_le_mul hs (Nat.sub_le B s))
  rw [Nat.mul_sub] at ht
  omega

end Overlap
