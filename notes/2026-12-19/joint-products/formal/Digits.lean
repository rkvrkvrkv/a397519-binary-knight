import Base
namespace DP

theorem agree_iff {k x y i : Nat} (hx : Word k x) (hy : Word k y)
    (hi : i ≤ k) : Agree bits x y i ↔ x % 4^i = y % 4^i := by
  constructor
  · induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      intro h
      have hlo := ih (by omega) (fun j hj => h j (by omega))
      have ht := h i (by omega)
      have hd : x / 4^i % 4 = y / 4^i % 4 := by
        have := hx.2 i hi
        have hy' := hy.2 i hi
        simp only [bits, decide_eq_decide] at ht
        omega
      rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul (x:=y), hlo, hd]
  · intro h j hj
    have eq := congrArg (· % 4^(j+1)) h
    dsimp only at eq
    have dvd := Nat.pow_dvd_pow 4 (show j+1 ≤ i by omega)
    rw [Nat.mod_mod_of_dvd _ dvd, Nat.mod_mod_of_dvd _ dvd, Nat.pow_succ] at eq
    unfold bits
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, eq]

end DP
