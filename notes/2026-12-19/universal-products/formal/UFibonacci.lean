import UTail

/-!
Sharp Fibonacci enumeration of separated labels.

After splitting positions into residue classes modulo the delay s,
the only forbidden adjacent pair in each class is 11. The rank reads
the last bit first and skips the preceding forced zero after a one.
-/

namespace DP.Gen

namespace Fib

def size : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n+2 => size (n+1) + size n

def rank (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | 1 => (x 0).toNat
  | n+2 => if x (n+1) then size (n+1) + rank x n else rank x (n+1)

theorem rank_lt (x : Nat → Bool) (n : Nat) : rank x n < size n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [rank,size]
    | 1 => exact Bool.toNat_lt _
    | n+2 =>
      have h := ih n (by omega)
      have h' := ih (n+1) (by omega)
      rw [rank,size]
      split <;> omega

def Valid (x : Nat → Bool) (n : Nat) : Prop :=
  ∀ i, i+1 < n → x i = true → x (i+1) ≠ true

theorem Valid.cut {x : Nat → Bool} {n k : Nat} (h : Valid x n) (hk : k ≤ n) : Valid x k :=
  fun i hi => h i (by omega)

theorem Valid.prev {x : Nat → Bool} {n : Nat} (h : Valid x (n+2)) (hx : x (n+1) = true) :
    x n = false :=
  Bool.eq_false_iff.mpr (fun z => h n (by omega) z hx)

theorem rank_inj {x y : Nat → Bool} {n : Nat} (hx : Valid x n) (hy : Valid y n)
    (h : rank x n = rank y n) : ∀ i, i < n → x i = y i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => intro i hi; omega
    | 1 =>
      intro i hi
      have ei : i = 0 := by omega
      subst i
      rw [rank, rank] at h
      cases a : x 0 <;> cases b : y 0 <;> simp [a,b] at h ⊢
    | n+2 =>
      intro i hi
      rw [rank, rank] at h
      cases hx' : x (n+1) <;> cases hy' : y (n+1) <;> simp only [hx',hy',if_true, Bool.false_eq_true, if_false] at h
      · by_cases eq : i = n+1
        · rw [eq,hx',hy']
        exact ih (n+1) (by omega) (hx.cut (by omega)) (hy.cut (by omega)) h i (by omega)
      · have := rank_lt x (n+1); omega
      · have := rank_lt y (n+1); omega
      · by_cases eq : i = n+1
        · rw [eq,hx',hy']
        by_cases eq' : i = n
        · rw [eq', hx.prev hx',hy.prev hy']
        exact ih n (by omega) (hx.cut (by omega)) (hy.cut (by omega))
          (Nat.add_left_cancel h) i (by omega)

theorem size_rate {u v : Nat} (hφ : u*v+v*v ≤ u*u) (h2 : u ≤ 2*v) (n : Nat) :
    size n * v^n * u ≤ u^n * (2*v) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simpa [size] using h2
    | 1 =>
      simp only [size, Nat.pow_one]
      rw [Nat.mul_comm u]; exact Nat.le_refl _
    | n+2 =>
      have ha := ih (n+1) (by omega)
      have hb := ih n (by omega)
      calc
        _ = (size (n+1) * v^(n+1) * u)*v + (size n * v^n * u)*(v*v) := by
          rw [size, Nat.add_mul, Nat.add_mul,Nat.pow_succ v (n+1),Nat.pow_succ v n]
          ac_rfl
        _ ≤ (u^(n+1) * (2*v))*v + (u^n * (2*v))*(v*v) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)
        _ = u^n * (2*v) * (u*v+v*v) := by
          rw [Nat.pow_succ, Nat.mul_add (u^n * (2*v))]
          ac_rfl
        _ ≤ u^n * (2*v) * (u*u) := Nat.mul_le_mul_left _ hφ
        _ = u^(n+2) * (2*v) := by rw [Nat.pow_succ,Nat.pow_succ]; ac_rfl

def chain (x : Nat → Bool) (s j t : Nat) : Bool := x (j + s*t)

theorem chain_valid {x : Nat → Bool} {s m j n : Nat}
    (h : ∀ i, i+s < m → x i = true → x (i+s) ≠ true)
    (bound : ∀ t, t < n → j+s*t < m) : Valid (chain x s j) n := by
  intro t ht
  have hh := bound (t+1) ht
  unfold chain
  rw [Nat.mul_succ,← Nat.add_assoc] at hh ⊢
  exact h _ hh

def total (q r s : Nat) := (size (q+1))^r * (size q)^(s-r)

theorem separated {α : Type} {S : α → Prop} {z : α → Nat → Bool} {s m q r : Nat}
    (hs : 0 < s) (hr : r ≤ s) (hm : r+s*q=m)
    (h : ∀ x, S x → ∀ i, i+s < m → z x i = true → z x (i+s) ≠ true) :
    ∃ f : α → Nat, (∀ x, S x → f x < total q r s) ∧
      ∀ x y, S x → S y → f x = f y → Agree z x y m := by
  have long : ∀ x, S x → ∀ j, j < r → Valid (chain (z x) s j) (q+1) := by
    intro x hx j hj
    apply chain_valid (h x hx)
    intro t ht
    have := Nat.mul_le_mul_left s (show t ≤ q by omega)
    omega
  have short : ∀ x, S x → ∀ j, j < s → Valid (chain (z x) s j) q := by
    intro x hx j hj
    apply chain_valid (h x hx)
    intro t ht
    have := Nat.mul_le_mul_left s (show t+1 ≤ q by omega)
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨f,fb,fd⟩ := Tree.tape S (size (q+1)) r
    (fun x j => rank (chain (z x) s j) (q+1)) (fun _ _ _ _ => rank_lt _ _)
  obtain ⟨g,gb,gd⟩ := Tree.tape S (size q) (s-r)
    (fun x j => rank (chain (z x) s (r+j)) q) (fun _ _ _ _ => rank_lt _ _)
  refine ⟨fun x => (size (q+1))^r * g x + f x,
    fun x hx => Tree.concat_lt (fb _ hx) (gb _ hx), ?_⟩
  intro x y hx hy eq i hi
  obtain ⟨ef,eg⟩ := Tree.concat_eq (fb _ hx) (fb _ hy) eq
  have hi' := Nat.mod_add_div i s
  have hi'' := Nat.mod_lt i hs
  by_cases hlt : i%s < r
  · have hq : i/s < q+1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ]; omega)
    have hxy := rank_inj (long x hx _ hlt) (long y hy _ hlt) (fd _ _ hx hy ef _ hlt) (i/s) hq
    simpa only [chain,hi'] using hxy
  · have hq : i/s < q := by
      by_cases hge : q ≤ i/s
      · have := Nat.mul_le_mul_left s hge; omega
      · omega
    let j := i%s-r
    have hj : j < s-r := by unfold j; omega
    have hj' : r + j = i%s := by unfold j; omega
    have hx' := short x hx (r+j) (by omega)
    have hy' := short y hy (r+j) (by omega)
    have hxy := rank_inj hx' hy' (gd _ _ hx hy eg j hj) (i/s) hq
    simpa only [chain,hj',hi'] using hxy

theorem total_rate {m q r s u v : Nat} (hφ : u*v+v*v ≤ u*u) (h2 : u ≤ 2*v)
    (hr : r ≤ s) (hm : r+s*q=m) :
    total q r s * v^m * u^s ≤ u^m * (2*v)^s := by
  have hqr : (q+1)*r + q*(s-r) = m := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm, ← Nat.mul_add,
      Nat.add_sub_of_le hr, Nat.mul_comm q]
    omega
  have hr' := Nat.add_sub_of_le hr
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (size_rate hφ h2 (q+1)) r)
                           (Nat.pow_le_pow_left (size_rate hφ h2 q) (s-r))
  simp only [Nat.mul_pow, ← Nat.pow_mul] at h
  calc
    _ = (size (q+1)^r * v^((q+1)*r) * u^r) *
        (size q^(s-r) * v^(q*(s-r)) * u^(s-r)) := by
      unfold total
      rw [← hqr, Nat.pow_add, show u^s = u^r * u^(s-r) by rw [← Nat.pow_add,hr']]
      ac_rfl
    _ ≤ _ := h
    _ = u^m * (2*v)^s := by
      rw [← hqr, Nat.pow_add, show (2*v)^s = (2*v)^r * (2*v)^(s-r) by rw [← Nat.pow_add,hr']]
      simp only [Nat.mul_pow]
      ac_rfl

end Fib

/-- Rational comparison for a forced tree at any growth exponent
    from the golden ratio up to two, avoiding real numbers. -/
theorem fib_shifted_codes {α : Type} {S : α → Prop} {z : α → Nat → Bool} {m s u v : Nat}
    (hφ : u*v+v*v ≤ u*u) (h2 : u ≤ 2*v) (hs : 0 < s) (h : Forced S z m s)
    (sep : ∀ x y, S x → S y → Agree z x y m → x = y) :
    ∃ T : Nat, T * v^m * u^s ≤ u^m * (2*v)^s ∧ Codes S T := by
  have hr : m%s ≤ s := Nat.le_of_lt (Nat.mod_lt m hs)
  have hm := Nat.mod_add_div m s
  obtain ⟨f,hf,hi⟩ := Fib.separated (z:=Tree.mark S z s) (S:=S) hs hr hm
    (fun _ hx _ hj => Tree.mark_separated h hs hx hj)
  exact ⟨_,Fib.total_rate hφ h2 hr hm, f,hf,
    fun x y hx hy he => sep x y hx hy (Tree.mark_decode hx hy (hi x y hx hy he))⟩

/-- Apply the Fibonacci estimate to the part of the second factor
    left after recovering its first n digits. -/
theorem tail_codes_fib {u v b d e k p a q s n : Nat} {neg : Bool}
    (hφ : u*v+v*v ≤ u*u) (h2 : u ≤ 2*v)
    (hb : 3 ≤ b) (hd : d < e) (_he : e < b) (_hk : 0 < k) (hs : 0 < s)
    (hdiv : b^s ∣ delta p q neg) (hnd : ¬b^(s+1) ∣ delta p q neg)
    (hn : 2*n ≤ k+1) (hn' : 1 ≤ n) (hp : b^(n-1) ≤ p)
    (S : Nat → Prop) (hS : ∀ c, S c → Row b d e k p a (q,c))
    (hpref : ∀ c u, S c → S u → Agree (bits b e) (p*c) (p*u) n) :
    ∃ T : Nat, T * v^(k+1-2*n) * u^s ≤ u^(k+1-2*n) * (2*v)^s ∧ Codes S T := by
  by_cases h : ∃ c, S c
  · obtain ⟨c,hc⟩ := h
    let m := k+1-2*n
    have hu := (hS c hc).punit
    have ht := forced (k:=k) hb hd p q s neg hu hdiv hnd (hS c hc).qlt S
      (fun r hr => ⟨(hS r hr).right, (hS r hr).bot⟩)
    let stream := fun r i => bits b e (p*r) (n+i)
    have hlen : k = n-1+(n+m) := by unfold m; omega
    have hf : Forced S stream m s := by
      intro i hi x hx
      obtain ⟨z,hz⟩ := ht (n+i) (by omega) x hx
      refine ⟨z, ?_⟩
      intro y u hy huw hxy hxu hby hbu
      have ht' := hz y u hy huw
        (Tail.join_prefix (hpref x y hx hy) hxy)
        (Tail.join_prefix (hpref x u hx huw) hxu) hby hbu
      dsimp only [stream]
      rw [← Nat.add_assoc]
      exact ht'
    apply fib_shifted_codes hφ h2 hs hf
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
