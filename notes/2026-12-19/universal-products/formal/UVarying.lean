import UFixedRate

/-!
The family may change with k. The only size restriction is that the
sum of squared heights (p+q)² has upper kth-root limit at most one.
This includes every family whose size and heights grow polynomially.
-/
namespace DP.Gen.Fixed

private theorem absorb {f c : Nat → Nat} {u v p q : Nat} (hv : 0 < v) (hu : 0 < u)
    (hq : 0 < q) (hl : u*q < p*v) (hc : RootUpper c 1 1)
    (hf : ∀ k, 0 < k → f k * v^k ≤ c k * u^k) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → A * f k * q^k ≤ p^k := by
  obtain ⟨K,hK⟩ := hc (p*v) (u*q) (Nat.mul_pos hu hq) (by simpa using hl) A
  refine ⟨K+1,?_⟩
  intro k hk
  apply Nat.le_of_mul_le_mul_right (c:=v^k) _ (Nat.pow_pos hv)
  calc
    _ = A*q^k*(f k*v^k) := by ac_rfl
    _ ≤ A*q^k*(c k*u^k) := Nat.mul_le_mul_left _ (hf k (by omega))
    _ = A*c k*(u*q)^k := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (p*v)^k := hK k (by omega)
    _ = _ := Nat.mul_pow _ _ _

private theorem cost_le (R : List (Nat × Nat)) : cost R 1 ≤ cost R 2 := by
  induction R with
  | nil => exact Nat.le_refl _
  | cons r R ih =>
    simp only [cost,List.map_cons,List.sum_cons,Nat.pow_one,Nat.pow_two] at *
    refine Nat.add_le_add ?_ ih
    rcases Nat.eq_zero_or_pos (r.1+r.2) with e|e
    · simp [e]
    · exact Nat.le_mul_of_pos_right _ e

private theorem pos {u v : Nat} (hv : 0 < v) (hp : u*v+v*v ≤ u*u) : 0 < u := by
  apply Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le _ hp)
  exact Nat.add_pos_right _ (Nat.mul_pos hv hv)

variable {b d e u v : Nat} {R : Nat → List (Nat × Nat)}

/-- Both upper bounds also hold for nonzero digits. -/
theorem varying_upper (hb : 3 ≤ b) (hd : d < e) (he : e < b) (hr : ∀ k, Reduced (R k))
    (hc : RootUpper (fun k => cost (R k) 2) 1 1)
    (hv : 0 < v) (hp : u*v+v*v ≤ u*u) (h2 : u ≤ 2*v) :
    RootUpper (fun k => pairCount b d e (R k) k) u v ∧
    RootUpper (fun k => restrictedCount b d e (R k) k) (u^2) (v^2) := by
  constructor
  · intro p q hq hl A
    refine absorb hv (pos hv hp) hq hl hc ?_ A
    intro k hk
    exact Nat.le_trans (pairs_bound hb hd he hk (hr k) hv hp h2)
      (Nat.mul_le_mul_right _ (cost_le _))
  · intro p q hq hl A
    refine absorb (Nat.pow_pos hv) (Nat.pow_pos (pos hv hp)) hq hl hc ?_ A
    exact fun k hk => collisions_bound hb hd he hk (hr k) hv hp h2

open ZeroRate

private theorem many_enough {J n : Nat} (h : ∀ k, J ≤ k → (b+1,b) ∈ R k)
    (hb : 3 ≤ b) (hd : 0 < e) (he : e < b) :
    fib (n+1) ≤ pairCount b 0 e (R (J+5+n)) (J+5+n) ∧
    (fib (n+1))^2 ≤ restrictedCount b 0 e (R (J+5+n)) (J+5+n) := by
  have monotone : fib (n+1) ≤ fib (n+1+J) := by
    clear h
    induction J with
    | zero => exact Nat.le_refl _
    | succ J ih =>
      rw [show n+1+J.succ = n+J+2 by omega, fib, show n+J+1 = n+1+J by omega]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
  have B : fib (n+J+3) = fib (n+1+J)+fib (n+J)+fib (n+1+J) := by
    rw [fib,fib, show n+J+1 = n+1+J by omega]
  have pos := fib_lower 1 1 (by decide) n
  simp at pos
  rw [show J+5+n = n+J+3+2 by omega]
  obtain ⟨hp,hc⟩ := golden_examples hb hd he (h (n+J+3+2) (by omega)) (n+J+3)
  refine ⟨Nat.le_trans (by omega) hp,Nat.le_trans ?_ hc⟩
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),Nat.pow_two,Nat.mul_right_comm]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem varying_lower (hb : 3 ≤ b) (hd : 0 < e) (he : e < b)
    (h : ∃ J, ∀ k, J ≤ k → (b+1,b) ∈ R k)
    (hv : 0 < v) (hp : u*u ≤ u*v+v*v) :
    RootLower (fun k => pairCount b 0 e (R k) k) u v ∧
    RootLower (fun k => restrictedCount b 0 e (R k) k) (u^2) (v^2) := by
  obtain ⟨J,hJ⟩ := h
  have lower := fib_lower u v (by simp only [Nat.pow_two]; exact hp)
  have H (n : Nat) := many_enough (R:=R) (J:=J) (n:=n) hJ hb hd he
  constructor
  · refine rootLower_of_tail _ (C:=1) (r:=J+5) hv ?_
    intro k
    rw [Nat.one_mul]
    exact Nat.le_trans (lower k) (Nat.mul_le_mul_left _ (H k).1)
  · refine rootLower_of_tail _ (C:=1) (r:=J+5) (Nat.pow_pos hv) ?_
    intro k
    rw [Nat.one_mul]
    have L := Nat.pow_le_pow_left (lower k) 2
    rw [Nat.mul_pow,Nat.pow_right_comm u,Nat.pow_right_comm v] at L
    exact Nat.le_trans L (Nat.mul_le_mul_left _ (H k).2)

/-- The two rational cuts give exact limits φ for pairs and φ² for
collisions. No convergence of the lists R k themselves is required. -/
theorem varying_sharp (hb : 3 ≤ b) (hd : 0 < e) (he : e < b) (hr : ∀ k, Reduced (R k))
    (hc : RootUpper (fun k => cost (R k) 2) 1 1)
    (h : ∃ J, ∀ k, J ≤ k → (b+1,b) ∈ R k) (hv : 0 < v) (h2 : u ≤ 2*v) :
    (u*v+v*v ≤ u*u →
      RootUpper (fun k => pairCount b 0 e (R k) k) u v ∧
      RootUpper (fun k => restrictedCount b 0 e (R k) k) (u^2) (v^2)) ∧
    (u*u ≤ u*v+v*v →
      RootLower (fun k => pairCount b 0 e (R k) k) u v ∧
      RootLower (fun k => restrictedCount b 0 e (R k) k) (u^2) (v^2)) :=
  ⟨fun hp => varying_upper hb hd he hr hc hv hp h2, varying_lower hb hd he h hv⟩

end DP.Gen.Fixed
