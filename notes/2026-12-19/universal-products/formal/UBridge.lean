import URateCuts
import URate

/-!
The explicit lower bound through the carry graph transfers to
all three natural measures, including the loss in Question 3.
-/
namespace DP.Gen.Rate

theorem lower_all_three (u v : Nat) (hv : 0 < v) (h : v < u)
    (hp : u^6+v^6 ≤ u^5*v + u^3*v^3 + u*v^5) :
    RootLower (collisionCount 4 2 3) (u^2) (v^2) ∧
    RootLower (fun k => loss (pairs 4 2 3 k)) (u^2) (v^2) ∧
    RootLower (fun k => ambiguous (pairs 4 2 3 k)) (u^2) (v^2) := by
  have hpv : 0 < v^2 := Nat.pow_pos hv
  have hc : RootLower (collisionCount 4 2 3) (u^2) (v^2) :=
    rootLower_of_tail _ hpv (collision_lower u v hv h hp)
  obtain ⟨_,hl,_,ha⟩ := growth_cuts (u:=u^2) (by decide : 2 ≤ 4)
    (by decide : 2 < 3) (by decide : 3 < 4) hpv
  exact ⟨hc,hl.mp hc,ha.mp hc⟩

theorem numerical_all_three :
    let U : Nat := 15061356795538388^2
    let V : Nat := 10000000000000000^2
    RootLower (collisionCount 4 2 3) U V ∧
    RootLower (fun k => loss (pairs 4 2 3 k)) U V ∧
    RootLower (fun k => ambiguous (pairs 4 2 3 k)) U V :=
  lower_all_three 15061356795538388 10000000000000000 (by decide) (by decide) (by decide)

/-- Every fixed multiple of the old lower bound (9/4)^k is
eventually smaller than the actual loss of distinct products. -/
theorem beyond_nine_fourths (A : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      A * 9^k ≤ loss (pairs 4 2 3 k) * 4^k :=
  numerical_all_three.2.1 9 4 (by decide) (by decide) A

end DP.Gen.Rate
