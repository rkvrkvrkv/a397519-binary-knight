import U61Graph
import URate

/-!
Two-sided rational certificates for the exact exponential rate of the
number of base-four 2,3 word pairs satisfying 49x = 61y.

All inequalities below are over the natural numbers. The final theorem
supplies bounds with a common denominator 2q, separated by one unit of
the numerator, for *every* q > 0. No estimates depend on q beyond the
two bases themselves. This result concerns one ratio, not the total
number of collisions.
-/

namespace DP.Gen.Rate

theorem upper_certificate {u v : Nat} (h : v < u)
    (hp : u^5*v + u^3*v^3 + u*v^5 ≤ u^6+v^6) (s : State) :
    v * step (weightAt u v) s ≤ u * weightAt u v s := by
  have tight : v*(v^4*(u-v)+u^3*v^2) ≤ u*(u^4*(u-v)) := by
    rw [Nat.mul_add,← Nat.mul_assoc v,← Nat.mul_assoc u,← Nat.pow_succ',← Nat.pow_succ',
        Nat.mul_sub, Nat.mul_sub, ← Nat.pow_succ,← Nat.pow_succ,
        Nat.mul_comm (v^5) u, Nat.mul_left_comm v (u^3),← Nat.pow_succ']
    change (u*v^5-v^6)+u^3*v^3 ≤ u^6-u^5*v
    have hh := Nat.mul_le_mul_right (v^5) (Nat.le_of_lt h)
    rw [← Nat.pow_succ'] at hh
    change v^6 ≤ u*v^5 at hh
    omega
  have exact_step : v*(u^3*v^2+u^3*v*(u-v)) = u*(u^3*v^2) := by
    rw [Nat.mul_add, ← Nat.mul_assoc v (u^3*v),
        show v * (u^3*v) = u^3*v^2 by rw [Nat.pow_two]; ac_rfl,
        Nat.mul_comm v (u^3*v^2), ← Nat.mul_add,
        Nat.add_sub_of_le (Nat.le_of_lt h),Nat.mul_comm u]
  cases s <;> simp only [weightAt,step]
  all_goals
    first
    | exact tight
    | exact Nat.le_of_eq exact_step
    | rw [Nat.add_comm]; exact tight
    | rw [Nat.add_comm]; exact Nat.le_of_eq exact_step
    | apply Nat.le_of_eq; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl

theorem weighted_upper {u v : Nat} (h : v < u)
    (hp : u^5*v + u^3*v^3 + u*v^5 ≤ u^6+v^6) (k : Nat) (s : State) :
    (v^k * weightAt u v .s0) * paths k s ≤ u^k * weightAt u v s := by
  induction k generalizing s with
  | zero => by_cases hs : s = .s0 <;> simp [paths,hs]
  | succ k ih =>
    have hh := monotone (v := fun t => (v^k * weightAt u v .s0) * paths k t)
      (w := fun t => u^k * weightAt u v t) ih s
    rw [scale,scale] at hh
    rw [paths, Nat.pow_succ u, Nat.pow_succ v, Nat.mul_assoc (u^k),
        Nat.mul_right_comm (v^k) v, Nat.mul_assoc (v^k * _),
        Nat.mul_left_comm (v^k * _) v]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left (u^k) (upper_certificate h hp s))
    rw [Nat.mul_left_comm (u^k) v]
    exact Nat.mul_le_mul_left _ hh

private theorem wpos {u v : Nat} (hv : 0 < v) (h : v < u) :
    0 < weightAt u v .s0 :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.lt_trans hv h)) (Nat.pow_pos hv)) (by omega)

/-- No multiplicative loss in the upper bound. -/
theorem ratio_upper {u v : Nat} (hv : 0 < v) (h : v < u)
    (hp : u^5*v + u^3*v^3 + u*v^5 ≤ u^6+v^6) (k : Nat) :
    v^k * ratioCount k ≤ u^k := by
  rw [ratioCount_eq]
  have z := weighted_upper h hp k .s0
  rw [Nat.mul_right_comm (v^k)] at z
  exact Nat.le_of_mul_le_mul_right z (wpos hv h)

/-- At length 13 all twelve states are present with enough paths to
dominate the normalized vector throughout 3/2 ≤ u/v ≤ 2. -/
private theorem initial_lower {u v : Nat} (hl : 3*v ≤ 2*u) (hr : u ≤ 2*v)
    (s : State) : weightAt u v s ≤ weightAt u v .s0 * paths 13 s := by
  have h : v ≤ u := by omega
  let w := weightAt u v .s0
  have a : u*v^3*(u-v) ≤ w := by
    calc
      _ = (u*v)*v^2*(u-v) := by rw [Nat.pow_succ v 2]; ac_rfl
      _ ≤ u^2*v^2*(u-v) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ h))
  have b : v^4*(u-v) ≤ w := by
    rw [show v^4 = v^2*v^2 by rw [← Nat.pow_add]]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2))
  have c : u^4*(u-v) ≤ w*4 := by
    rw [show u^4 = u^2*u^2 by rw [← Nat.pow_add]]
    have h2 := Nat.pow_le_pow_left hr 2
    rw [Nat.mul_pow] at h2
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (u^2) h2)) ?_
    change u^2*(4*v^2)*(u-v) ≤ u^2*v^2*(u-v)*4
    apply Nat.le_of_eq; ac_rfl
  have d : u^3*v*(u-v) ≤ w*2 := by
    rw [Nat.pow_succ u 2]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left (u^2) hr))) ?_
    change u^2*(2*v)*v*(u-v) ≤ u^2*v^2*(u-v)*2
    apply Nat.le_of_eq; rw [Nat.pow_two v]; ac_rfl
  have e : u^3*v^2 ≤ w*3 := by
    rw [Nat.pow_succ u 2]
    have hp : u ≤ (u-v)*3 := by omega
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (u^2) hp)) ?_
    change u^2*((u-v)*3)*v^2 ≤ u^2*v^2*(u-v)*3
    apply Nat.le_of_eq; ac_rfl
  have f : weightAt u v s ≤ w *
      (match s with
       | .m4 | .s24 => 4
       | .s9 | .s11 => 2
       | .s8 | .s12 => 3
       | _ => 1) := by
    cases s <;> simp only [Nat.mul_one] <;> first | exact a | exact b | exact c | exact d | exact e | exact Nat.le_refl w
  exact Nat.le_trans f (Nat.mul_le_mul_left _ (by cases s <;> decide))

theorem weighted_lower {u v : Nat} (hv : 0 < v) (hl : 3*v ≤ 2*u) (hr : u ≤ 2*v)
    (hp : u^6+v^6 ≤ u^5*v + u^3*v^3 + u*v^5) (k : Nat) (s : State) :
    u^k * weightAt u v s ≤ (v^k * weightAt u v .s0) * paths (13+k) s := by
  induction k generalizing s with
  | zero =>
    rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
    exact initial_lower hl hr s
  | succ k ih =>
    have hh := monotone (v := fun t => u^k * weightAt u v t)
      (w := fun t => (v^k * weightAt u v .s0) * paths (13+k) t) ih s
    rw [scale,scale] at hh
    rw [show 13+k.succ = (13+k)+1 by omega, paths, Nat.pow_succ u, Nat.pow_succ v,
        Nat.mul_assoc (u^k),Nat.mul_right_comm (v^k) v, Nat.mul_assoc (v^k * _),
        Nat.mul_left_comm (v^k * _) v]
    refine Nat.le_trans (Nat.mul_le_mul_left (u^k) (certificate (by omega) hp s)) ?_
    rw [Nat.mul_left_comm (u^k) v]
    exact Nat.mul_le_mul_left _ hh

/-- The lower estimate has a fixed length shift independent of u and v. -/
theorem ratio_lower {u v : Nat} (hv : 0 < v) (hl : 3*v ≤ 2*u) (hr : u ≤ 2*v)
    (hp : u^6+v^6 ≤ u^5*v + u^3*v^3 + u*v^5) (k : Nat) :
    u^k ≤ v^k * ratioCount (13+k) := by
  rw [ratioCount_eq]
  have z := weighted_lower hv hl hr hp k .s0
  rw [Nat.mul_right_comm (v^k)] at z
  exact Nat.le_of_mul_le_mul_right z (wpos hv (by omega))

/-- The homogenized polynomial is nonpositive here. -/
def Below (u v : Nat) := u^6+v^6 ≤ u^5*v + u^3*v^3 + u*v^5

private theorem scale_below (u v q : Nat) : Below (u*q) (v*q) ↔
    (u^6+v^6)*q^6 ≤ (u^5*v + u^3*v^3 + u*v^5)*q^6 := by
  simp only [Below,Nat.mul_pow,Nat.add_mul]
  have h1 : (u^5*q^5)*(v*q) = u^5*v*q^6 := by rw [Nat.pow_succ q 5]; ac_rfl
  have h2 : (u^3*q^3)*(v^3*q^3) = u^3*v^3*q^6 := by
    rw [show q^6 = q^3*q^3 by rw [← Nat.pow_add]]; ac_rfl
  have h3 : u*q*(v^5*q^5) = u*v^5*q^6 := by rw [Nat.pow_succ q 5]; ac_rfl
  rw [h1,h2,h3]

/-- At each positive resolution q the rational exponential rates differ
by just 1/(2q), with opposite polynomial signs. -/
theorem ratio_bracket (q : Nat) (hq : 0 < q) :
    ∃ u, 3*q ≤ u ∧ u < 4*q ∧ Below u (2*q) ∧ ¬ Below (u+1) (2*q) ∧
      (∀ k, u^k ≤ (2*q)^k * ratioCount (13+k)) ∧
      (∀ k, (2*q)^k * ratioCount k ≤ (u+1)^k) := by
  have hl : Below (3*q) (2*q) := by
    rw [scale_below]
    exact Nat.mul_le_mul_right _ (by decide)
  have hr : ¬ Below (4*q) (2*q) := by
    rw [scale_below]
    exact fun h => absurd (Nat.le_of_mul_le_mul_right h (Nat.pow_pos hq)) (by decide)
  let P (i : Nat) := Below (3*q+i) (2*q)
  obtain ⟨i,hi,pi,hm⟩ := cap_max P hl q
  have hlt : i < q := by
    apply Nat.lt_of_not_ge
    intro h
    apply hr
    rw [show 4*q = 3*q+i by omega]
    exact pi
  have hn : ¬ Below (3*q+i+1) (2*q) :=
    fun h => absurd (hm (i+1) (by omega) h) (by omega)
  refine ⟨3*q+i,by omega,by omega,pi,hn,?_,?_⟩
  · exact ratio_lower (by omega) (by omega) (by omega) pi
  · exact ratio_upper (by omega) (by omega) (Nat.le_of_not_le hn)

theorem ratio_numerical (k : Nat) :
    15061356795538388^k ≤ 10000000000000000^k * ratioCount (13+k) ∧
    10000000000000000^k * ratioCount k ≤ 15061356795538389^k :=
  ⟨ratio_lower (by decide) (by decide) (by decide) (by decide) k,
   ratio_upper (by decide) (by decide) (by decide) k⟩

end DP.Gen.Rate
