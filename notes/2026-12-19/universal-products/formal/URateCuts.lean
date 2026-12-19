import UEquiv

/-!
Rational upper and lower cuts for the kth-root growth. Every upper
or lower threshold transfers exactly between the three counting
conventions, without assuming that any kth-root limit exists.
-/

namespace DP.Gen

/-- Rational form of limsup f(k)^(1/k) ≤ u/v, for v positive. -/
def RootUpper (f : Nat → Nat) (u v : Nat) : Prop :=
  ∀ p q : Nat, 0 < q → u*q < p*v → ∀ A : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k →
    A * f k * q^k ≤ p^k

/-- Rational form of liminf f(k)^(1/k) ≥ u/v, for v positive. -/
def RootLower (f : Nat → Nat) (u v : Nat) : Prop :=
  ∀ p q : Nat, 0 < q → p*v < u*q → ∀ A : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k →
    A * p^k ≤ f k * q^k

namespace SameRate

private theorem between {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a*d < c*b) :
    ∃ x y : Nat, 0 < x ∧ 0 < y ∧ a*y < x*b ∧ x*d < c*y := by
  refine ⟨a*d+c*b,2*b*d,by omega,Nat.mul_pos (Nat.mul_pos (by decide) hb) hd,?_,?_⟩
  · rw [show a*(2*b*d) = 2*(a*d)*b by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hb
  · rw [show c*(2*b*d) = 2*(c*b)*d by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hd

variable {f g : Nat → Nat} {u v : Nat}

theorem symm (h : SameRate f g) : SameRate g f := by
  intro a b hab A
  obtain ⟨K,hK⟩ := h a b hab A
  exact ⟨K,fun k hk => ⟨(hK k hk).2,(hK k hk).1⟩⟩

theorem upper (h : SameRate f g) (hv : 0 < v) (hf : RootUpper f u v) :
    RootUpper g u v := by
  intro p q hq hp A
  obtain ⟨x,y,hx,hy,hxy,hyx⟩ := between hv hq hp
  obtain ⟨K,hK⟩ := hf x y hy hxy 1
  obtain ⟨J,hJ⟩ := h _ _ hyx A
  refine ⟨max K J,?_⟩
  intro k hk
  have hf' := hK k (by omega)
  rw [Nat.one_mul] at hf'
  apply Nat.le_of_mul_le_mul_right (c:=x^k) _ (Nat.pow_pos hx)
  calc
    _ = A * g k * (x*q)^k := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ f k * (p*y)^k := (hJ k (by omega)).2
    _ = p^k * (f k * y^k) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ p^k * x^k := Nat.mul_le_mul_left _ hf'

theorem lower (h : SameRate f g) (hv : 0 < v) (hf : RootLower f u v) :
    RootLower g u v := by
  intro p q hq hp A
  obtain ⟨x,y,hx,hy,hxy,hyx⟩ := between hq hv hp
  obtain ⟨K,hK⟩ := hf x y hy hyx 1
  obtain ⟨J,hJ⟩ := h _ _ hxy A
  refine ⟨max K J,?_⟩
  intro k hk
  have hf' := hK k (by omega)
  rw [Nat.one_mul] at hf'
  apply Nat.le_of_mul_le_mul_right (c:=x^k) _ (Nat.pow_pos hx)
  calc
    _ ≤ A * p^k * (f k * y^k) := Nat.mul_le_mul_left _ hf'
    _ = A * f k * (p*y)^k := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ g k * (x*q)^k := (hJ k (by omega)).1
    _ = g k * q^k * x^k := by rw [Nat.mul_pow]; ac_rfl

theorem upper_iff (h : SameRate f g) (hv : 0 < v) :
    RootUpper f u v ↔ RootUpper g u v :=
  ⟨h.upper hv,h.symm.upper hv⟩

theorem lower_iff (h : SameRate f g) (hv : 0 < v) :
    RootLower f u v ↔ RootLower g u v :=
  ⟨h.lower hv,h.symm.lower hv⟩

end SameRate

theorem growth_cuts {b d e u v : Nat} (hb : 2 ≤ b) (hd : d < e) (he : e < b) (hv : 0 < v) :
    let C := collisionCount b d e
    let L := fun k => loss (pairs b d e k)
    let M := fun k => ambiguous (pairs b d e k)
    (RootUpper C u v ↔ RootUpper L u v) ∧ (RootLower C u v ↔ RootLower L u v) ∧
    (RootUpper C u v ↔ RootUpper M u v) ∧ (RootLower C u v ↔ RootLower M u v) := by
  obtain ⟨hCL,hCM,_⟩ := same_rates hb hd he
  exact ⟨hCL.upper_iff hv,hCL.lower_iff hv,hCM.upper_iff hv,hCM.lower_iff hv⟩

/-- A fixed constant can be absorbed in any positive exponential gap. -/
theorem absorb_constant (x y C : Nat) (h : x < y) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → C*x^k ≤ y^k := by
  refine ⟨C*x+1,?_⟩
  intro k hk
  by_cases z : x=0
  · rw [z,Nat.zero_pow (by omega : 0 < k),Nat.mul_zero]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left (c:=x) _ (by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm x C]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Comparison.bernoulli_step x y h _)

/-- A bound with a finite offset and a constant prefactor implies
the corresponding limiting lower comparison. -/
theorem rootLower_of_tail (f : Nat → Nat) {u v C r : Nat} (hv : 0 < v)
    (hf : ∀ k, u^k ≤ C*v^k*f (r+k)) : RootLower f u v := by
  intro p q hq h A
  have hc : 0 < C := by
    have hh := hf 0
    by_cases hz : C=0
    · simp [hz] at hh
    · omega
  obtain ⟨K,hK⟩ := absorb_constant _ _ (A*p^r*C) h
  refine ⟨r+K,?_⟩
  intro k hk
  obtain ⟨n,rfl⟩ : ∃ n, k=r+n := ⟨k-r,by omega⟩
  apply Nat.le_of_mul_le_mul_left (c:=C*v^n) _ (Nat.mul_pos hc (Nat.pow_pos hv))
  calc
    _ = A*p^r*C*(p*v)^n := by rw [Nat.pow_add, Nat.mul_pow]; ac_rfl
    _ ≤ (u*q)^n := hK n (by omega)
    _ = u^n*q^n := Nat.mul_pow u q n
    _ ≤ C*v^n*f (r+n)*q^(r+n) := Nat.mul_le_mul (hf n) (Nat.pow_le_pow_right hq (by omega))
    _ = C*v^n*(f (r+n)*q^(r+n)) := Nat.mul_assoc _ _ _

/-- The companion upper comparison for a bound with offset and prefactor. -/
theorem rootUpper_of_tail (f : Nat → Nat) {u v C r : Nat} (hv : 0 < v)
    (hf : ∀ k, f (r+k)*v^k ≤ C*u^k) : RootUpper f u v := by
  intro p q _ h A
  have hp : 0 < p := by
    by_cases hz : p=0
    · simp [hz] at h
    · omega
  obtain ⟨K,hK⟩ := absorb_constant _ _ (A*q^r*C) h
  refine ⟨r+K,?_⟩
  intro k hk
  obtain ⟨n,rfl⟩ : ∃ n, k=r+n := ⟨k-r,by omega⟩
  apply Nat.le_of_mul_le_mul_right (c:=v^n) _ (Nat.pow_pos hv)
  calc
    _ = A*q^r*q^n*(f (r+n)*v^n) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ A*q^r*q^n*(C*u^n) := Nat.mul_le_mul_left _ (hf n)
    _ = A*q^r*C*(u*q)^n := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (p*v)^n := hK n (by omega)
    _ = p^n*v^n := Nat.mul_pow p v n
    _ ≤ p^(r+n)*v^n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by omega))

end DP.Gen
