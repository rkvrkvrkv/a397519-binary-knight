import Records
open Knight
namespace AuditProjection

def proj (k v : Nat) := 2^k + v % 2^k

/-- R3 (67). A lower layer projection has already occurred. -/
theorem project {a : Nat → Nat} (g : Greedy a) {t k : Nat}
    (hi : 2^(k+1) ≤ a t) :
    2^k ≤ proj k (a t) ∧ proj k (a t) < 2^(k+1) ∧
    ∃ r < t, a r = proj k (a t) := by
  have pos := Nat.two_pow_pos k
  have rem := Nat.mod_lt (a t) pos
  have cap : proj k (a t) < 2^(k+1) := by
    unfold proj
    rw [Nat.pow_succ]
    omega
  refine ⟨by unfold proj; omega,cap,earlier g (Nat.lt_of_lt_of_le cap hi) ?_⟩
  intro i zi
  apply legal g
  have low : i < k := by
    by_cases zero : k=0
    · subst k
      have z1 : proj 0 (a t) = 1 := by unfold proj; omega
      rw [z1] at zi
      unfold ZeroBit at zi
      have h : Nat.log2 1 = 0 := by decide
      have e : i = 0 := by omega
      subst i
      exact False.elim (by revert zi; decide)
    exact Records.smallBit cap (by omega) zi
  have l := (Nat.le_log2 (by omega : a t ≠ 0)).mpr hi
  have bb := zi.2
  unfold proj at bb
  rw [Nat.testBit_two_pow_add_gt low, Nat.testBit_mod_two_pow] at bb
  exact ⟨by omega,by simpa [low] using bb⟩

/-- The suffix code lives in an interval of exactly 2^(j-k) possible labels. -/
theorem labels {v k j : Nat} (kj : k ≤ j) (lo : 2^j ≤ v) (hi : v < 2^(j+1)) :
    2^(j-k) ≤ v / 2^k ∧ v / 2^k < 2^(j-k)+2^(j-k) := by
  have f : 2^j = 2^(j-k)*2^k := by rw [← Nat.pow_add, Nat.sub_add_cancel kj]
  rw [Nat.pow_succ] at hi
  rw [f] at lo hi
  have d := Nat.div_lt_iff_lt_mul (x:=v) (y:=2^(j-k)) (Nat.two_pow_pos k)
  constructor
  · omega
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k),Nat.add_mul]
    omega

theorem recover {x y k : Nat} (p : proj k x = proj k y)
    (q : x / 2^k = y / 2^k) : x=y := by
  unfold proj at p
  have a := Nat.mod_add_div x (2^k)
  have b := Nat.mod_add_div y (2^k)
  rw [q] at a
  omega

/-- (72), cardinality after forbidding the endpoints of delayed gaps.
    This abstracts the geometry, it does not assert such a list exists. -/
theorem leftOver (nV nA delayed bad ends keep : Nat)
    (v : 32*nA ≤ nV) (d : delayed ≤ nA) (b : bad ≤ 2*delayed)
    (cover : nV ≤ keep+bad+ends) : 15*nV ≤ 16*(keep+ends) := by
  omega
#print axioms project
#print axioms labels
#print axioms recover
#print axioms leftOver
end AuditProjection
