import U61Pairs
import UUpper61
import URateCuts

/-!
Sharp exponential growth of the 61/49 slice of base-four collisions.
If two adjacent rationals on the grid 1/(2q) bracket the carry
polynomial root, their squares bracket the growth of this slice.
The estimates have no q-dependent prefactor or length shift.
-/

namespace DP.Gen.Rate

private theorem choose_lower {n : Nat} (h : 2 ≤ n) :
    n^2 ≤ 4 * (n*(n-1)/2) := by
  by_cases h2 : n = 2
  · subst n
    decide
  have hh := Nat.mul_le_mul_right n (show 3 ≤ n by omega)
  rw [Nat.pow_two,Nat.mul_sub,Nat.mul_one]
  omega

private theorem choose_upper (n : Nat) :
    2 * (n*(n-1)/2) ≤ n^2 := by
  rw [Nat.pow_two, Nat.mul_sub, Nat.mul_one]
  omega

/-- Two extra digits give a factor at least two in the number of
solutions. This absorbs the loss in converting N² to N(N-1)/2. -/
theorem slice_lower {u v : Nat} (hv : 0 < v) (hl : 3*v ≤ 2*u) (hr : u ≤ 2*v)
    (hp : Below u v) (k : Nat) :
    (u^2)^k ≤ (v^2)^k * ratioCollisions (15+k) := by
  have h2 : 2*v^2 ≤ u^2 := by
    have hh := Nat.pow_le_pow_left hl 2
    rw [Nat.mul_pow, Nat.mul_pow, show (3:Nat)^2=9 by decide,
      show (2:Nat)^2=4 by decide] at hh
    omega
  have h : 2*u^k ≤ v^k * ratioCount (15+k) := by
    apply Nat.le_of_mul_le_mul_left (c:=v^2) _ (Nat.pow_pos hv)
    rw [← Nat.mul_assoc,Nat.mul_comm (v^2) 2, ← Nat.mul_assoc (v^2),← Nat.pow_add]
    refine Nat.le_trans (Nat.mul_le_mul_right _ h2) ?_
    rw [← Nat.pow_add, show 15+k = 13+(2+k) by omega]
    exact ratio_lower hv hl hr hp _
  have hn : 2 ≤ ratioCount (15+k) := by
    have hh := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (show v ≤ u by omega) k)
    rw [Nat.mul_comm 2 (v^k)] at hh
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hh h) (Nat.pow_pos hv)
  have sq := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow,Nat.mul_pow, Nat.pow_right_comm u, Nat.pow_right_comm v,
    show (2:Nat)^2=4 by decide] at sq
  rw [ratioCollisions_eq]
  apply Nat.le_of_mul_le_mul_left (c:=4) _ (by decide)
  rw [Nat.mul_left_comm 4 ((v^2)^k)]
  exact Nat.le_trans sq (Nat.mul_le_mul_left _ (choose_lower hn))

theorem slice_upper {u v : Nat} (hv : 0 < v) (h : v < u)
    (hp : u^5*v + u^3*v^3 + u*v^5 ≤ u^6+v^6) (k : Nat) :
    2 * ratioCollisions k * (v^2)^k ≤ (u^2)^k := by
  have sq := Nat.pow_le_pow_left (ratio_upper hv h hp k) 2
  rw [Nat.mul_pow,Nat.pow_right_comm v,Nat.pow_right_comm u,Nat.mul_comm] at sq
  rw [ratioCollisions_eq]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (choose_upper _)) sq

theorem slice_lower_cut {u v : Nat} (hv : 0 < v) (hl : 3*v ≤ 2*u) (hr : u ≤ 2*v)
    (hp : Below u v) : RootLower ratioCollisions (u^2) (v^2) := by
  apply rootLower_of_tail (C:=1) (r:=15) _ (Nat.pow_pos hv)
  intro k
  rw [Nat.one_mul]
  exact slice_lower hv hl hr hp k

theorem slice_upper_cut {u v : Nat} (hv : 0 < v) (h : v < u)
    (hp : u^5*v + u^3*v^3 + u*v^5 ≤ u^6+v^6) :
    RootUpper ratioCollisions (u^2) (v^2) := by
  apply rootUpper_of_tail (C:=1) (r:=0) _ (Nat.pow_pos hv)
  intro k
  rw [Nat.one_mul,Nat.zero_add]
  have hh := slice_upper hv h hp k
  rw [Nat.mul_assoc] at hh
  omega

/-- Rational cuts of width less than 2/q for every positive q.
Both ends are certified by opposite signs of the carry polynomial. -/
theorem slice_bracket (q : Nat) (hq : 0 < q) :
    ∃ u, 3*q ≤ u ∧ u < 4*q ∧ Below u (2*q) ∧ ¬ Below (u+1) (2*q) ∧
      (u+1)^2 < u^2 + 8*q ∧
      RootLower ratioCollisions (u^2) ((2*q)^2) ∧
      RootUpper ratioCollisions ((u+1)^2) ((2*q)^2) := by
  obtain ⟨u,hl,hr,hp,hn,_⟩ := ratio_bracket q hq
  refine ⟨u,hl,hr,hp,hn,?_,slice_lower_cut (by omega) (by omega) (by omega) hp,
    slice_upper_cut (by omega) (by omega) (Nat.le_of_not_le hn)⟩
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.pow_two]
  omega

theorem slice_numerical :
    RootLower ratioCollisions (15061356795538388^2) (10000000000000000^2) ∧
    RootUpper ratioCollisions (15061356795538389^2) (10000000000000000^2) := by
  constructor
  · exact slice_lower_cut (by decide) (by decide) (by decide) (by unfold Below; decide)
  · exact slice_upper_cut (by decide) (by decide) (by decide)

end DP.Gen.Rate
