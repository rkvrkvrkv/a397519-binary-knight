import UCarry

namespace DP.Gen.Rate

/-- The state symmetry s ↦ 20−s leaves six weights. At t=u/v the
corresponding positive vector, divided by its component at zero,
has entries 1, 1/t, 1/t², t², t, t/(t−1). -/
def weightAt (u v : Nat) : State → Nat
  | .s0 | .s20 => u^2*v^2*(u-v)
  | .m5 | .s25 => u*v^3*(u-v)
  | .s5 | .s15 => v^4*(u-v)
  | .m4 | .s24 => u^4*(u-v)
  | .s9 | .s11 => u^3*v*(u-v)
  | .s8 | .s12 => u^3*v^2

theorem certificate {u v : Nat} (h : v < u)
    (hp : u^6+v^6 ≤ u^5*v + u^3*v^3 + u*v^5) (s : State) :
    u * weightAt u v s ≤ v * step (weightAt u v) s := by
  have tight : u*(u^4*(u-v)) ≤ v*(v^4*(u-v)+u^3*v^2) := by
    rw [Nat.mul_add,← Nat.mul_assoc u,← Nat.mul_assoc v,← Nat.pow_succ',← Nat.pow_succ',
        Nat.mul_sub, Nat.mul_sub, ← Nat.pow_succ,← Nat.pow_succ,
        Nat.mul_comm (v^5) u, Nat.mul_left_comm v (u^3),← Nat.pow_succ']
    change u^6-u^5*v ≤ (u*v^5-v^6)+u^3*v^3
    omega
  have exact_step : u*(u^3*v^2) = v*(u^3*v^2+u^3*v*(u-v)) := by

    rw [Nat.mul_add, ← Nat.mul_assoc v (u^3*v), show v * (u^3*v) = u^3*v^2 by rw [Nat.pow_two]; ac_rfl,
       Nat.mul_comm v (u^3*v^2), ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt h),Nat.mul_comm u]
  cases s <;> simp only [weightAt,step]
  all_goals
    first
    | exact tight
    | exact Nat.le_of_eq exact_step
    | rw [Nat.add_comm]; exact tight
    | rw [Nat.add_comm]; exact Nat.le_of_eq exact_step
    | apply Nat.le_of_eq; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl


/-- A common initial scale, selected without real-valued arithmetic. -/
def start (u v : Nat) :=
  u^2*v^2*(u-v) + u*v^3*(u-v) + v^4*(u-v) +
  u^4*(u-v) + u^3*v*(u-v) + u^3*v^2

theorem weighted_growth {u v : Nat} (h : v < u)
    (hp : u^6+v^6 ≤ u^5*v + u^3*v^3 + u*v^5) (r : Nat) (s : State) :
    u^r * weightAt u v s ≤ (v^r * start u v) * paths (16+r) s := by
  induction r generalizing s with
  | zero =>
    rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
    have pos : 0 < paths 16 s := by cases s <;> decide
    refine Nat.le_trans ?_ (Nat.le_mul_of_pos_right _ pos)
    cases s <;> simp only [start,weightAt] <;> omega
  | succ r ih =>
    have hh := monotone (v := fun t => u^r * weightAt u v t)
      (w := fun t => (v^r * start u v) * paths (16+r) t) ih s
    rw [scale,scale] at hh
    rw [show 16+r.succ = (16+r)+1 by omega, paths, Nat.pow_succ u, Nat.pow_succ v,
        Nat.mul_assoc (u^r),Nat.mul_right_comm (v^r) v, Nat.mul_assoc (v^r * _),
        Nat.mul_left_comm (v^r * _) v]
    refine Nat.le_trans (Nat.mul_le_mul_left (u^r) (certificate h hp s)) ?_
    rw [Nat.mul_left_comm (u^r) v]
    exact Nat.mul_le_mul_left _ hh

theorem many (r : Nat) : 2 ≤ paths (16+r) .s0 := by
  have g : 3^r * 5 ≤ 2^r * paths (16+r) .s0 := growth r .s0
  have h : 2^r ≤ 3^r := Nat.pow_le_pow_left (by decide) r
  exact Nat.le_of_mul_le_mul_left (c:=2^r) (by omega) (Nat.two_pow_pos r)

/-- For each rational t = u/v > 1 below the largest root of
t^6 − t^5 − t^3 − t + 1 and in the region where the polynomial
is nonpositive, the collision count is bounded below by
a positive constant times t^(2k) for every k ≥ 16. -/
theorem collision_lower (u v : Nat) (hv : 0 < v) (h : v < u)
    (hp : u^6+v^6 ≤ u^5*v + u^3*v^3 + u*v^5) (r : Nat) :
    (u^2)^r ≤ (3 * start u v)^2 * (v^2)^r * collisionCount 4 2 3 (16+r) := by
  let M := paths (16+r) .s0
  let m := M / 2
  have hu : 0 < u := by omega
  have hpos : 0 < weightAt u v .s0 :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hu) (Nat.pow_pos hv)) (by omega)
  have he : 2 ≤ M := many r
  have hcap : 2*m ≤ M := by unfold m; omega
  have hmin : M ≤ 3*m := by unfold m; omega
  have low : m*m ≤ collisionCount 4 2 3 (16+r) :=
    rectangle (by omega) hcap (realizable (16+r) .s0)
  have bound : u^r ≤ (3 * start u v) * v^r * m := by
    refine Nat.le_trans (Nat.le_mul_of_pos_right _ hpos)
      (Nat.le_trans (weighted_growth h hp r .s0) ?_)
    rw [show 3 * start u v * v^r * m = (v^r * start u v) * (3*m) by ac_rfl]
    exact Nat.mul_le_mul_left _ hmin
  have sq := Nat.pow_le_pow_left bound 2
  rw [Nat.mul_pow,Nat.mul_pow, ← Nat.pow_mul u, ← Nat.pow_mul v, Nat.mul_comm r 2,
      Nat.pow_mul u, Nat.pow_mul v,Nat.pow_two m] at sq
  exact Nat.le_trans sq (Nat.mul_le_mul_left _ low)

/-- An explicit rigorous lower comparison exceeding (9/4)^k. -/
theorem numerical_lower (r : Nat) :
    (15061356795538388^2)^r ≤
      (3 * start 15061356795538388 10000000000000000)^2 * (10000000000000000^2)^r *
      collisionCount 4 2 3 (16+r) :=
  collision_lower _ _ (by decide) (by decide) (by decide) r

end DP.Gen.Rate
