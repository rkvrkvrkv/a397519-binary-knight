import Tree
import Row
import Shift

/-!
For a fixed reduced ratio and fixed n-digit prefix of the right-hand
entry, the next k+1-2n digits determine the remaining row parameter.
-/

namespace DP

namespace Tail

theorem unit4 {p : Nat} (h : p%2 = 1) : Nat.gcd p 4 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec 4 p]
  rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with e | e <;> rw [e] <;> decide

theorem join_prefix {p x y n i : Nat} (h : Agree bits (p*x) (p*y) n)
    (ht : Agree (fun c j => bits (p*c) (n+j)) x y i) :
    Agree bits (p*x) (p*y) (n+i) := by
  intro j hj
  by_cases hh : j < n
  · exact h j hh
  · have eq : bits (p*x) (n+(j-n)) = bits (p*y) (n+(j-n)) := ht (j-n) (by omega)
    rw [show n+(j-n) = j by omega] at eq
    exact eq

theorem short {p x k n m : Nat} (hp : 4^(n-1) ≤ p) (h : k = n-1+m)
    (hx : Word k (p*x)) : x < 4^m := by
  apply Nat.lt_of_mul_lt_mul_left (a := 4^(n-1))
  rw [← Nat.pow_add, ← h]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hp) hx.1

end Tail

/-- Compress the unspecified high part of a ratio fibre. No rounding
of a real growth constant or assumption about the number of leaves. -/
theorem tail_codes {k p a q s n : Nat} {neg : Bool} (hs : 0 < s)
    (hdiv : 4^s ∣ delta p q neg) (hnd : ¬4^(s+1) ∣ delta p q neg)
    (hn : 2*n ≤ k+1) (hn' : 1 ≤ n) (hp : 4^(n-1) ≤ p)
    (S : Nat → Prop) (hS : ∀ c, S c → Row k p a (q,c))
    (hpref : ∀ c d, S c → S d → Agree bits (p*c) (p*d) n) :
    ∃ T : Nat, T*T*3^s ≤ 3^(k+1-2*n)*4^s ∧ Codes S T := by
  by_cases h : ∃ c, S c
  · obtain ⟨c,hc⟩ := h
    let m := k+1-2*n
    have hu := Tail.unit4 (hS c hc).podd
    have ht := forced (k:=k) p q s neg hu hdiv hnd (hS c hc).qlt S
      (fun d hd => ⟨(hS d hd).right, (hS d hd).bot⟩)
    let v := fun d i => bits (p*d) (n+i)
    have hlen : k = n-1+(n+m) := by unfold m; omega
    have hf : Forced S v m s := by
      intro i hi x hx
      obtain ⟨b,hb⟩ := ht (n+i) (by omega) x hx
      refine ⟨b, ?_⟩
      intro y z hy hz hxy hxz hby hbz
      have e := hb y z hy hz
        (Tail.join_prefix (hpref x y hx hy) hxy)
        (Tail.join_prefix (hpref x z hx hz) hxz) hby hbz
      dsimp only [v]
      rw [← Nat.add_assoc]
      exact e
    apply shifted_codes hs hf
    intro x y hx hy eq
    have hx' : Word k (p*x) := (hS x hx).right
    have hy' : Word k (p*y) := (hS y hy).right
    have hxy := Tail.join_prefix (hpref x y hx hy) eq
    have hpref' := (agree_iff hx' hy' (by omega : n+m ≤ k)).mp hxy
    have he := Shift.mod_cancel_mul hu hpref'
    rw [Nat.mod_eq_of_lt (Tail.short hp hlen hx'), Nat.mod_eq_of_lt (Tail.short hp hlen hy')] at he
    exact he
  · refine ⟨0, by simp, fun _ => 0, ?_, ?_⟩
    · intro c hc; exact False.elim (h ⟨c,hc⟩)
    · intro c d hc; exact False.elim (h ⟨c,hc⟩)

end DP
