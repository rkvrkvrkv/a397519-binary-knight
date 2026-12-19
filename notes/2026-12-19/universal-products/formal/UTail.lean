import UShift

/-!
For a fixed reduced ratio and fixed n-digit prefix of the right-hand
entry, the next k+1-2n digits determine the remaining row parameter.
The alphabet, including any removed terminal zeros, affects neither
the branching estimate nor the count of coded positions.
-/

namespace DP.Gen

namespace Tail

theorem join_prefix {b e p x y n i : Nat} (h : Agree (bits b e) (p*x) (p*y) n)
    (ht : Agree (fun c j => bits b e (p*c) (n+j)) x y i) :
    Agree (bits b e) (p*x) (p*y) (n+i) := by
  intro j hj
  by_cases hh : j < n
  · exact h j hh
  · have eq : bits b e (p*x) (n+(j-n)) = bits b e (p*y) (n+(j-n)) := ht (j-n) (by omega)
    rw [show n+(j-n) = j by omega] at eq
    exact eq

theorem short {b d e p x k n m : Nat} (hp : b^(n-1) ≤ p) (h : k = n-1+m)
    (hx : Clean b d e k (p*x)) : x < b^m := by
  apply Nat.lt_of_mul_lt_mul_left (a := b^(n-1))
  rw [← Nat.pow_add, ← h]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hp) hx.1.1

end Tail

/-- Compress the unspecified high part of a ratio fibre. No rounding
    of a real growth constant or assumption about the number of leaves. -/
theorem tail_codes {b d e k p a q s n : Nat} {neg : Bool}
    (hb : 3 ≤ b) (hd : d < e) (_he : e < b) (_hk : 0 < k) (hs : 0 < s)
    (hdiv : b^s ∣ delta p q neg) (hnd : ¬b^(s+1) ∣ delta p q neg)
    (hn : 2*n ≤ k+1) (hn' : 1 ≤ n) (hp : b^(n-1) ≤ p)
    (S : Nat → Prop) (hS : ∀ c, S c → Row b d e k p a (q,c))
    (hpref : ∀ c u, S c → S u → Agree (bits b e) (p*c) (p*u) n) :
    ∃ T : Nat, T*T*3^s ≤ 3^(k+1-2*n)*4^s ∧ Codes S T := by
  by_cases h : ∃ c, S c
  · obtain ⟨c,hc⟩ := h
    let m := k+1-2*n
    have hu := (hS c hc).punit
    have ht := forced (k:=k) hb hd p q s neg hu hdiv hnd (hS c hc).qlt S
      (fun r hr => ⟨(hS r hr).right, (hS r hr).bot⟩)
    let v := fun r i => bits b e (p*r) (n+i)
    have hlen : k = n-1+(n+m) := by unfold m; omega
    have hf : Forced S v m s := by
      intro i hi x hx
      obtain ⟨z,hz⟩ := ht (n+i) (by omega) x hx
      refine ⟨z, ?_⟩
      intro y u hy huw hxy hxu hby hbu
      have ht' := hz y u hy huw
        (Tail.join_prefix (hpref x y hx hy) hxy)
        (Tail.join_prefix (hpref x u hx huw) hxu) hby hbu
      dsimp only [v]
      rw [← Nat.add_assoc]
      exact ht'
    apply shifted_codes hs hf
    intro x y hx hy eq
    have hx' : Clean b d e k (p*x) := (hS x hx).right
    have hy' : Clean b d e k (p*y) := (hS y hy).right
    have hxy := Tail.join_prefix (hpref x y hx hy) eq
    have hpref' := (agree_iff hx' hy' (by omega : n+m ≤ k)).mp hxy
    have hyx := Shift.mod_cancel_mul hu hpref'
    rw [Nat.mod_eq_of_lt (Tail.short hp hlen hx'), Nat.mod_eq_of_lt (Tail.short hp hlen hy')] at hyx
    exact hyx
  · refine ⟨0, by simp, fun _ => 0, ?_, ?_⟩
    · intro c hc; exact False.elim (h ⟨c,hc⟩)
    · intro c u hc; exact False.elim (h ⟨c,hc⟩)

end DP.Gen
