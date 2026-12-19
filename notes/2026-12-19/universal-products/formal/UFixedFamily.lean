import UFixed

/-!
Filter the existing lists, so a collision matching both inner entries
is counted only once. The proof sums over the prescribed reduced ratios.
-/
namespace DP.Gen.Fixed

def Reduced (R : List (Nat × Nat)) :=
  ∀ r ∈ R, 0 < r.2 ∧ r.2 < r.1 ∧ Nat.gcd r.1 r.2 = 1

def cost (R : List (Nat × Nat)) (n : Nat) :=
  (R.map fun r => (r.1+r.2)^n).sum

def pairCount (b d e : Nat) (R : List (Nat × Nat)) (k : Nat) :=
  ((pairs b d e k).filter fun z => R.any fun r => decide (r.2*z.1 = r.1*z.2)).length

def restrictedCount (b d e : Nat) (R : List (Nat × Nat)) (k : Nat) :=
  ((collisions b d e k).filter fun z => R.any fun r =>
    decide (r.2*z.1 = r.1*z.2.1 ∨ r.2*z.1 = r.1*z.2.2.1)).length

private theorem combine {α : Type} {v u n k : Nat} {R : List (Nat × Nat)}
    {F : Nat × Nat → α → Prop} (hr : Reduced R)
    (bound : ∀ r, 0 < r.2 → r.2 < r.1 → Nat.gcd r.1 r.2 = 1 →
      ∃ T, T*(v^n)^k ≤ (r.1+r.2)^n*(u^n)^k ∧ Codes (F r) T) :
    ∃ T, T*(v^n)^k ≤ cost R n*(u^n)^k ∧ Codes (fun x => ∃ r ∈ R, F r x) T := by
  induction R with
  | nil => exact ⟨0,by simp,codes_empty (by simp)⟩
  | cons r R ih =>
    obtain ⟨hq,hlt,hg⟩ := hr r (by simp)
    obtain ⟨T,ht,hc⟩ := bound r hq hlt hg
    obtain ⟨M,hm,hf⟩ := ih (fun z hz => hr z (List.mem_cons_of_mem _ hz))
    refine ⟨T+M,?_,Series.join hc hf ?_⟩
    · simp only [cost,List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add ht hm
    · rintro x ⟨t,ht,h⟩
      rcases List.mem_cons.mp ht with e|e
      · exact Or.inl (e ▸ h)
      · exact Or.inr ⟨t,e,h⟩

/-- Count actual unordered k-digit pairs. The coefficient is the sum
of numerators and denominators, independent of k and of the digits. -/
theorem pairs_bound {b d e k u v : Nat} {R : List (Nat × Nat)}
    (hb : 3 ≤ b) (hd : d < e) (he : e < b) (hk : 0 < k) (hr : Reduced R)
    (hv : 0 < v) (hφ : u*v+v*v ≤ u*u) (h2 : u ≤ 2*v) :
    pairCount b d e R k * v^k ≤ cost R 1 * u^k := by
  obtain ⟨T,ht,hc⟩ := combine (v:=v) (u:=u) (n:=1) (k:=k)
    (F:=fun r => Edge (Allowed b d e k) r.1 r.2) hr (by
      intro r hq hlt hg
      simp only [Nat.pow_one]
      exact allowed hb hd hk (by omega) hq hg hv hφ h2)
  rw [Nat.pow_one, Nat.pow_one] at ht
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_le_codes hc
    ((pairs_nodup b hd he k).sublist List.filter_sublist) ?_)) ht
  rintro ⟨x,y⟩ hw
  obtain ⟨hw,h⟩ := List.mem_filter.mp hw
  obtain ⟨r,hrm,e⟩ := List.any_eq_true.mp h
  obtain ⟨hx,hy,_⟩ := (mem_pairs hk (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he).mp hw
  have E : r.2*x = r.1*y := of_decide_eq_true e
  refine ⟨r,hrm,hx,hy,?_,E⟩
  intro eq
  change x = y at eq
  rw [eq] at E
  exact Nat.ne_of_lt (hr r hrm).2.1 (Nat.mul_right_cancel (positive_input (Nat.le_trans (by decide : 2 ≤ 3) hb) hy) E)

private theorem square {α : Type} {S : α → Prop} {T : Nat} (hc : Codes S T) :
    Codes (fun t : α × α => S t.1 ∧ S t.2) (T^2) := by
  rw [Nat.pow_two]
  refine codes_fibres Prod.fst (fun _ h => h.1) hc ?_
  intro a _
  refine coded_image hc (fun b => (a,b)) ?_
  rintro ⟨x,y⟩ ⟨⟨_,hy⟩,e⟩
  change x = a at e
  exact ⟨y,hy,by rw [e]⟩

private def Hit (b d e k : Nat) (r : Nat × Nat) (z : Nat × Nat × Nat × Nat) :=
  Collision b d e k z ∧ (r.2*z.1 = r.1*z.2.1 ∨ r.2*z.1 = r.1*z.2.2.1)

private theorem opposite {X U V W p q : Nat} (hp : 0 < X)
    (h : X*W = U*V) (eq : q*X = p*U) : q*V = p*W := by
  apply Nat.mul_left_cancel hp
  rw [← Nat.mul_assoc,Nat.mul_comm X q,eq,Nat.mul_assoc,← h,Nat.mul_left_comm]

private theorem rectangles {b d e k u v : Nat} {r : Nat × Nat}
    (hb : 3 ≤ b) (hd : d < e) (hk : 0 < k)
    (hq : 0 < r.2) (hlt : r.2 < r.1) (hg : Nat.gcd r.1 r.2 = 1)
    (hv : 0 < v) (hφ : u*v+v*v ≤ u*u) (h2 : u ≤ 2*v) :
    ∃ T, T*(v^2)^k ≤ (r.1+r.2)^2*(u^2)^k ∧ Codes (Hit b d e k r) T := by
  obtain ⟨T,ht,hc⟩ := allowed hb hd hk (by omega) hq hg hv hφ h2
  refine ⟨T^2,?_,coded_image (square hc)
    (fun t => (t.1.1, max t.1.2 t.2.1, min t.1.2 t.2.1, t.2.2)) ?_⟩
  · have H := Nat.pow_le_pow_left ht 2
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k 2,
      Nat.pow_mul, Nat.pow_mul] at H
    exact H
  · rintro ⟨X,U,V,W⟩ ⟨⟨hx,hu,hv,hw,hwv,hvu,hux,E⟩,eq⟩
    change W < V at hwv
    change V ≤ U at hvu
    change U < X at hux
    change X*W = U*V at E
    have H := positive_input (Nat.le_trans (by decide : 2 ≤ 3) hb) hx
    rcases eq with eq|eq
    · refine ⟨((X,U),(V,W)),⟨⟨hx,hu,Nat.ne_of_gt hux,eq⟩,
        ⟨hv,hw,Nat.ne_of_gt hwv,opposite H E eq⟩⟩,?_⟩
      simp only [Nat.max_eq_left hvu,Nat.min_eq_right hvu]
    · rw [Nat.mul_comm U V] at E
      refine ⟨((X,V),(U,W)),⟨⟨hx,hv,Nat.ne_of_gt (by change V < X; omega),eq⟩,
        ⟨hu,hw,Nat.ne_of_gt (by change W < U; omega),opposite H E eq⟩⟩,?_⟩
      simp only [Nat.max_eq_right hvu,Nat.min_eq_left hvu]

/-- Count the actual collision sublist matching at least one ratio
in either direction from the largest to an inner factor. -/
theorem collisions_bound {b d e k u v : Nat} {R : List (Nat × Nat)}
    (hb : 3 ≤ b) (hd : d < e) (he : e < b) (hk : 0 < k) (hr : Reduced R)
    (hv : 0 < v) (hφ : u*v+v*v ≤ u*u) (h2 : u ≤ 2*v) :
    restrictedCount b d e R k * (v^2)^k ≤ cost R 2 * (u^2)^k := by
  obtain ⟨T,ht,hc⟩ := combine (v:=v) (u:=u) (n:=2) (k:=k) (F:=Hit b d e k) hr
    (fun _ hq hlt hg => rectangles hb hd hk hq hlt hg hv hφ h2)
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_le_codes hc
    ((collisions_nodup b hd he k).sublist List.filter_sublist) ?_)) ht
  intro z hz
  obtain ⟨hz,h⟩ := List.mem_filter.mp hz
  obtain ⟨r,hrm,eq⟩ := List.any_eq_true.mp h
  exact ⟨r,hrm,(mem_collisions hk (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he).mp hz,of_decide_eq_true eq⟩

end DP.Gen.Fixed
