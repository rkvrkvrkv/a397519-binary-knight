import Digits
import Ratio

namespace DP
theorem pos_of_word {k x : Nat} (hk : 0 < k) (hx : Word k x) : 0 < x := by
  have h := hx.2 0 hk
  simp at h
  omega

theorem word_low {k x : Nat} (hk : 0 < k) (hx : Word k x) : 2 ≤ x % 4 := by
  simpa using hx.2 0 hk

theorem get_level {D k : Nat} (hd : 0 < D) (hD : D < 4^k) :
    ∃ i, i < k ∧ 4^i ∣ D ∧ ¬ 4^(i+1) ∣ D := by
  exact lt_of_next 0 (Nat.zero_le _) (by simp)
where
  lt_of_next (j : Nat) (hj : j ≤ k) (h : 4^j ∣ D) :
      ∃ i, i < k ∧ 4^i ∣ D ∧ ¬ 4^(i+1) ∣ D := by
    by_cases e : j = k
    · subst j
      exact absurd (Nat.le_of_dvd hd h) (by omega)
    by_cases ne : 4^(j+1) ∣ D
    · exact lt_of_next (j+1) (by omega) ne
    · exact ⟨j, by omega, h, ne⟩
  termination_by k-j

theorem divdiff {x y d : Nat} (h : y ≤ x) : d ∣ x-y ↔ x%d = y%d := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have e := Nat.add_mod (x-y) y d
  rw [Nat.sub_add_cancel h] at e
  constructor
  · intro hm
    simpa [hm] using e
  · intro hm
    have := Nat.mod_add_div x d
    have := Nat.mod_add_div y d
    have e' : x-y = d*(x/d-y/d) := by
      rw [Nat.mul_sub]; omega
    rw [e',Nat.mul_mod_right]

theorem odd_diff_digit {k x y i r : Nat} (hx : Word k x) (hy : Word k y)
    (hi : i < k) (hh : x-y = 4^i*r) (hlt : y < x) : r%4 ≠ 2 := by
  have dl : x % 4^i = y % 4^i := (divdiff (Nat.le_of_lt hlt)).mp ⟨r,hh⟩
  have hx' := Nat.mod_add_div x (4^i)
  have hy' := Nat.mod_add_div y (4^i)
  have e : x / 4^i = r + y / 4^i := by
    apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<4) (n:=i))
    rw [Nat.mul_add]
    omega
  have xl := hx.2 i hi
  have yl := hy.2 i hi
  rw [e] at xl
  omega

theorem factor_kind {k a c p q : Nat} (hk : 0 < k) (hp : 0 < p) (hq : 0 < q)
    (hca : c < a) (h1 : Word k (p*a)) (h2 : Word k (p*c))
    (h3 : Word k (q*a)) (h4 : Word k (q*c)) : p%2 = q%2 := by
  have pn : p%4 ≠ 0 := by
    have := word_low hk h1
    rw [Nat.mul_mod] at this
    intro e
    simp [e] at this
  have qn : q%4 ≠ 0 := by
    have := word_low hk h3
    rw [Nat.mul_mod] at this
    intro e
    simp [e] at this
  have hal := Nat.le_mul_of_pos_left a hp
  obtain ⟨i,hi,hd,hnd⟩ := get_level (D:=a-c) (by omega) (k:=k) (by have := h1.1; omega)
  obtain ⟨r,hr⟩ := hd
  have rn : r%4 ≠ 0 := by
    intro e
    obtain ⟨u,hu⟩ := Nat.dvd_iff_mod_eq_zero.mpr e
    apply hnd
    exact ⟨u, by rw [hr, hu, Nat.pow_succ, Nat.mul_assoc]⟩
  have pp := odd_diff_digit h1 h2 hi (r:=p*r)
    (by rw [← Nat.mul_sub,hr,Nat.mul_left_comm]) (Nat.mul_lt_mul_of_pos_left hca hp)
  have qq := odd_diff_digit h3 h4 hi (r:=q*r)
    (by rw [← Nat.mul_sub,hr,Nat.mul_left_comm]) (Nat.mul_lt_mul_of_pos_left hca hq)
  rw [Nat.mul_mod] at pp qq
  have decide4 : ∀ a b t : Fin 4, a.val ≠ 0 → b.val ≠ 0 → t.val ≠ 0 →
      a.val*t.val%4 ≠ 2 → b.val*t.val%4 ≠ 2 → a.val%2=b.val%2 := by decide
  have e := decide4 ⟨p%4,by omega⟩ ⟨q%4,by omega⟩ ⟨r%4,by omega⟩ pn qn rn pp qq
  change p%4%2 = q%4%2 at e
  omega

theorem pq_unit {k a c p q : Nat} (hk : 0 < k) (hp : 0 < p) (hq : 0 < q)
    (hca : c < a) (h1 : Word k (p*a)) (h2 : Word k (p*c))
    (h3 : Word k (q*a)) (h4 : Word k (q*c)) (hg : Nat.gcd p q = 1) :
    p%2=1 ∧ q%2=1 := by
  have e := factor_kind hk hp hq hca h1 h2 h3 h4
  by_cases z : p%2=0
  · have := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr z) (Nat.dvd_iff_mod_eq_zero.mpr (e.symm.trans z))
    rw [hg] at this
    omega
  · omega

end DP
