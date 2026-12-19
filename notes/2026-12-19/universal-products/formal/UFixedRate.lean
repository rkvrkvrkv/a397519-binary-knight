import URatioPairs
import UFixedFamily
import UZeroRate

/-!
Sharp square-root thresholds for a fixed family of ratios. Above one,
the sign of p² − 3pq + q² tests the position of p/q relative to φ².
The rational change of variable x = 2 − q/p keeps x on the same side
of φ while moving x² strictly closer to φ².
-/
namespace DP.Gen.Fixed

private theorem close {p q : Nat} (hq : 0 < q) (hlt : q < p) :
    ∃ u v, 0 < v ∧ u ≤ 2*v ∧
      (3*p*q < p*p+q*q → u*v+v*v ≤ u*u ∧ (u^2)*q < p*(v^2)) ∧
      (p*p+q*q < 3*p*q → u*u ≤ u*v+v*v ∧ p*(v^2) < (u^2)*q) := by
  let u := 2*p-q
  have E : u+q = 2*p := by omega
  have H : u*u + 3*p*q = u*p+p*p+p*p+q*q := by
    have A := congrArg (· * u) E
    have B := congrArg (· * q) E
    have C := congrArg (· * p) E
    simp only [Nat.add_mul,Nat.mul_assoc] at A B C ⊢
    rw [Nat.mul_comm q u,Nat.mul_comm p u] at A
    rw [Nat.mul_comm q p] at C
    omega
  have eq : (u-p)*(u*p+p*p) + p*p^2 = (u-p)*(u*u) + u^2*q := by
    calc
      _ = (u-p)*(u*p) + ((u-p)+p)*(p*p) := by
        rw [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.add_assoc]
      _ = ((u-p)+p)*(u*p) := by
        rw [show (u-p)+p = u by omega,Nat.mul_left_comm u p]
        rw [← Nat.add_mul,show (u-p)+p = u by omega]
      _ = u*u*p := by rw [show (u-p)+p = u by omega, Nat.mul_assoc]
      _ = _ := by
        rw [Nat.pow_two, Nat.mul_comm (u-p),← Nat.mul_add,show (u-p)+q = p by omega]
  have pos : 0 < u-p := by omega
  refine ⟨u,p,by omega,by omega,?_,?_⟩
  · intro h
    have H' : u*p+p*p < u*u := by omega
    have := Nat.mul_lt_mul_of_pos_left H' pos
    exact ⟨Nat.le_of_lt H',by omega⟩
  · intro h
    have H' : u*u < u*p+p*p := by omega
    have := Nat.mul_lt_mul_of_pos_left H' pos
    exact ⟨Nat.le_of_lt H',by omega⟩

/-- Every fixed family has upper kth-root limit at most φ². -/
theorem golden_upper {b d e p q : Nat} {R : List (Nat × Nat)}
    (hb : 3 ≤ b) (hd : d < e) (he : e < b) (hr : Reduced R)
    (hq : 0 < q) (hlt : q < p) (h : 3*p*q < p*p+q*q) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * restrictedCount b d e R k * q^k ≤ p^k := by
  obtain ⟨u,v,hv,h2,hφ,_⟩ := close hq hlt
  obtain ⟨hp,hl⟩ := hφ h
  have hy : 0 < v^2 := Nat.pow_pos hv
  refine rootUpper_of_tail (restrictedCount b d e R) (u:=u^2)
    (C:=cost R 2 * u^2) (r:=1) hy ?_ p q hq hl A
  intro k
  have H := collisions_bound (k:=1+k) hb hd he (by omega) hr hv hp h2
  rw [Nat.pow_add (u^2),Nat.pow_one,← Nat.mul_assoc] at H
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by omega))) H

open ZeroRate

/-- At length n+2 the isolated-digit construction gives at least
fib n distinct solutions and hence at least binom(fib n,2) collisions.
The restricted list may contain additional ratios. -/
theorem golden_examples {b e : Nat} {R : List (Nat × Nat)}
    (hb : 3 ≤ b) (hd : 0 < e) (he : e < b) (hr : (b+1,b) ∈ R) (n : Nat) :
    fib n ≤ pairCount b 0 e R (n+2) ∧
    fib n * (fib n-1) / 2 ≤ restrictedCount b 0 e R (n+2) := by
  obtain ⟨f,hf,hi⟩ := many hb hd he n
  let L := (List.range (fib n)).map fun i => ((b+1)*f i,b*f i)
  have length : L.length = fib n := by simp [L]
  have nd : L.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j h1 h2 ne eq
    exact ne (hi _ _ (List.mem_range.mp h1) (List.mem_range.mp h2)
      (Nat.mul_left_cancel (by omega : 0 < b+1) (Prod.mk.inj eq).1))
  have sol : ∀ z ∈ L, RatioPairs.Solution b 0 e (b+1) b (n+2) z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have H := hf i (List.mem_range.mp hi)
    exact ⟨H.2,put (by omega) hb he H.1 (Or.inl rfl),Nat.mul_left_comm _ _ _⟩
  have H := RatioPairs.le_slice (by omega) hb hd he (by omega) (by omega) nd sol
  rw [length] at H
  constructor
  · rw [← length]
    apply RatioPairs.length_le nd
    rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy,eq⟩ := sol _ hz
    change b*x = (b+1)*y at eq
    have le : y ≤ x := Nat.le_of_mul_le_mul_left (by
      rw [eq]; exact Nat.mul_le_mul_right _ (by omega)) (by omega : 0 < b)
    exact List.mem_filter.mpr ⟨(mem_pairs (by omega) (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he).mpr ⟨hx,hy,le⟩,
      List.any_eq_true.mpr ⟨(b+1,b),hr,decide_eq_true eq⟩⟩
  · refine Nat.le_trans H (RatioPairs.length_le
      ((collisions_nodup b hd he (n+2)).sublist List.filter_sublist) ?_)
    intro z hz
    obtain ⟨hz,eq⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨hz,List.any_eq_true.mpr ⟨(b+1,b),hr,eq⟩⟩

private theorem fib_binom (n : Nat) :
    (fib (n+1))^2 ≤ fib (n+3) * (fib (n+3)-1) / 2 := by
  have B : fib (n+3) = fib (n+1)+fib n+fib (n+1) := by
    rw [fib,fib]
  have pos := fib_lower 1 1 (by decide) n
  simp at pos
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),Nat.pow_two,Nat.mul_right_comm]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- On {0,e}, any family containing (b+1)/b reaches φ². -/
theorem golden_lower {b e p q : Nat} {R : List (Nat × Nat)}
    (hb : 3 ≤ b) (hd : 0 < e) (he : e < b) (hr : (b+1,b) ∈ R)
    (hq : 0 < q) (hlt : q < p) (h : p*p+q*q < 3*p*q) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * p^k ≤ restrictedCount b 0 e R k * q^k := by
  obtain ⟨u,v,hv,_,_,hφ⟩ := close hq hlt
  obtain ⟨hp,hl⟩ := hφ h
  have hy : 0 < v^2 := Nat.pow_pos hv
  refine rootLower_of_tail (restrictedCount b 0 e R) (u:=u^2)
    (C:=1) (r:=5) hy ?_ p q hq hl A
  intro k
  have H := Nat.pow_le_pow_left (fib_lower u v (by simp only [Nat.pow_two]; exact hp) k) 2
  rw [Nat.mul_pow,Nat.pow_right_comm u,Nat.pow_right_comm v] at H
  rw [Nat.one_mul,show 5+k = k+3+2 by omega]
  exact Nat.le_trans H (Nat.mul_le_mul_left _ (Nat.le_trans (fib_binom k)
    (golden_examples hb hd he hr (k+3)).2))

/-- For the pair counts, x ↦ (2x+1)/(x+1) moves a test rational
strictly towards φ while preserving its side. -/
private theorem step {p q : Nat} (hq : 0 < q) :
    ∃ u v, 0 < v ∧ u ≤ 2*v ∧
      (p*q+q*q < p*p → u*v+v*v ≤ u*u ∧ u*q < p*v) ∧
      (p*p < p*q+q*q → u*u ≤ u*v+v*v ∧ p*v < u*q) := by
  refine ⟨2*p+q,p+q,by omega,by omega,?_⟩
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm q p,Nat.mul_left_comm _ 2]
  omega

theorem pair_upper {b d e p q : Nat} {R : List (Nat × Nat)}
    (hb : 3 ≤ b) (hd : d < e) (he : e < b) (hr : Reduced R)
    (hq : 0 < q) (h : p*q+q*q < p*p) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * pairCount b d e R k * q^k ≤ p^k := by
  obtain ⟨u,v,hv,h2,hφ,_⟩ := step (p:=p) hq
  obtain ⟨hp,hl⟩ := hφ h
  refine rootUpper_of_tail (pairCount b d e R) (u:=u)
    (C:=cost R 1 * u) (r:=1) hv ?_ p q hq hl A
  intro k
  have H := pairs_bound (k:=1+k) hb hd he (by omega) hr hv hp h2
  rw [Nat.pow_add u,Nat.pow_one,← Nat.mul_assoc] at H
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv (by omega))) H

theorem pair_lower {b e p q : Nat} {R : List (Nat × Nat)}
    (hb : 3 ≤ b) (hd : 0 < e) (he : e < b) (hr : (b+1,b) ∈ R)
    (hq : 0 < q) (h : p*p < p*q+q*q) (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * p^k ≤ pairCount b 0 e R k * q^k := by
  obtain ⟨u,v,hv,_,_,hφ⟩ := step (p:=p) hq
  obtain ⟨hp,hl⟩ := hφ h
  refine rootLower_of_tail (pairCount b 0 e R) (u:=u)
    (C:=1) (r:=3) hv ?_ p q hq hl A
  intro k
  have H := fib_lower u v (by simp only [Nat.pow_two]; exact hp) k
  rw [Nat.one_mul,show 3+k = k+1+2 by omega]
  exact Nat.le_trans H (Nat.mul_le_mul_left _ (golden_examples hb hd he hr (k+1)).1)

/-- Rational definition of a kth-root limit, tested on both sides
of the unique root above one of a specified polynomial L−R. -/
def RootAt (f : Nat → Nat) (L R : Nat → Nat → Nat) :=
  ∀ p q : Nat, 0 < q → q < p →
    (L p q < R p q → ∀ A : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k → A*p^k ≤ f k*q^k) ∧
    (R p q < L p q → ∀ A : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k → A*f k*q^k ≤ p^k)

/-- Sharp pair and collision exponents φ and φ² for any fixed reduced
family containing (b+1)/b on the alphabet {0,e}. -/
theorem sharp {b e : Nat} {R : List (Nat × Nat)}
    (hb : 3 ≤ b) (hd : 0 < e) (he : e < b) (hr : Reduced R) (h : (b+1,b) ∈ R) :
    RootAt (pairCount b 0 e R) (fun p _ => p*p) (fun p q => p*q+q*q) ∧
    RootAt (restrictedCount b 0 e R) (fun p q => p*p+q*q) (fun p q => 3*p*q) :=
  ⟨fun _ _ hq _ => ⟨pair_lower hb hd he h hq, pair_upper hb hd he hr hq⟩,
   fun _ _ hq hlt => ⟨golden_lower hb hd he h hq hlt, golden_upper hb hd he hr hq hlt⟩⟩

theorem singleton_sharp {b e : Nat} (hb : 3 ≤ b) (hd : 0 < e) (he : e < b) :
    RootAt (pairCount b 0 e [(b+1,b)]) (fun p _ => p*p) (fun p q => p*q+q*q) ∧
    RootAt (restrictedCount b 0 e [(b+1,b)]) (fun p q => p*p+q*q) (fun p q => 3*p*q) := by
  refine sharp hb hd he ?_ (by simp)
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨by dsimp; omega,Nat.lt_succ_self _,
    by dsimp; rw [Nat.add_comm, Nat.gcd_add_self_left,Nat.gcd_one_left]⟩

end DP.Gen.Fixed
