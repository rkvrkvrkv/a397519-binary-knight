import URateCuts

/-!
For any two-digit alphabet containing zero, a uniform Fibonacci lower
bound. No assumption on gcd(b,e) is needed. The ratio (b+1)/b
links b*x to (b+1)*x whenever the nonzero digits of x are isolated.
Two independent words tagged by disjoint suffixes give a collision.
-/

namespace DP.Gen.ZeroRate

def fib : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n+2 => fib (n+1) + fib n

def Good (b e k x : Nat) : Prop :=
  Allowed b 0 e k x ∧ Allowed b 0 e (k+1) ((b+1)*x)

variable {b e k x y : Nat}

theorem put (hk : 0 < k) (hb : 3 ≤ b) (he : e < b) (hx : Allowed b 0 e k x)
    {t : Nat} (ht : t = 0 ∨ t = e) : Allowed b 0 e (k+1) (b*x+t) := by
  have hp : 0 < b := by omega
  have ht' : t < b := by omega
  apply (allowed_step hk hp).mpr
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt ht', Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt ht']
  exact ⟨hx,ht⟩

theorem put_zero (hk : 0 < k) (hb : 3 ≤ b) (he : e < b) (hx : Good b e k x) :
    Good b e (k+1) (b*x) := by
  refine ⟨put hk hb he hx.1 (.inl rfl),?_⟩
  rw [Nat.mul_left_comm (b+1) b]
  exact put (by omega) hb he hx.2 (.inl rfl)

theorem put_both (hk : 0 < k) (hb : 3 ≤ b) (he : e < b) (hx : Good b e k x) :
    Good b e (k+2) (b*(b*x)+e) := by
  refine ⟨put (by omega) hb he (put_zero hk hb he hx).1 (.inr rfl),?_⟩
  have hh : (b+1)*(b*(b*x)+e) = b*(b*((b+1)*x)+e)+e := by
    rw [Nat.mul_add, Nat.add_mul b 1 e, Nat.one_mul, Nat.mul_add]
    ac_rfl
  rw [hh]
  exact put (by omega) hb he (put (by omega) hb he hx.2 (.inr rfl)) (.inr rfl)

private theorem separate (_hb : 3 ≤ b) (hd : 0 < e) (he : e < b) (x y : Nat) :
    b*x ≠ b*y+e := by
  intro h
  have hh := congrArg (· % b) h
  dsimp only at hh
  rw [Nat.mul_add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt he] at hh
  omega

/-- Distinct inputs of length n+1. The first is e. One may then
append 0, or append the two digits 0,e. -/
theorem many (hb : 3 ≤ b) (hd : 0 < e) (he : e < b) (n : Nat) :
    ∃ f : Nat → Nat, (∀ i, i < fib n → Good b e (n+1) (f i)) ∧
      ∀ i j, i < fib n → j < fib n → f i = f j → i=j := by
  have init : Good b e 1 e := by
    have h : Allowed b 0 e 1 e := (mem_words (by decide) (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he).mp (by simp [words])
    refine ⟨h,?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    exact put (by decide) hb he h (.inr rfl)
  have hp : 0 < b := by omega
  match n with
  | 0 => exact ⟨fun _ => e,fun _ _ => init,by simp [fib]⟩
  | 1 => exact ⟨fun _ => b*e,fun _ _ => put_zero (by decide) hb he init,by simp [fib]⟩
  | n+2 =>
    obtain ⟨f,hf,fi⟩ := many hb hd he (n+1)
    obtain ⟨g,hg,gi⟩ := many hb hd he n
    rw [fib]
    refine ⟨fun i => if i < fib (n+1) then b*f i else b*(b*g (i-fib (n+1)))+e,?_,?_⟩
    · intro i hi
      dsimp
      split
      · exact put_zero (by omega) hb he (hf _ (by omega))
      · exact put_both (by omega) hb he (hg _ (by omega))
    · intro i j hi hj eq
      dsimp at eq
      split at eq <;> split at eq
      · exact fi _ _ (by omega) (by omega) (Nat.mul_left_cancel hp eq)
      · exact (separate hb hd he _ _ eq).elim
      · exact (separate hb hd he _ _ eq.symm).elim
      · have := gi (i-fib (n+1)) (j-fib (n+1)) (by omega) (by omega)
          (Nat.mul_left_cancel hp (Nat.mul_left_cancel hp (Nat.add_right_cancel eq)))
        omega
termination_by n

/-- For x > y cross the two ratio-pairs. The two middle factors
may occur in either order. The outer two always identify x and y. -/
theorem crossing (hk : 0 < k) (hb : 3 ≤ b) (he : e < b)
    (hx : Good b e k x) (hy : Good b e k y) (hlt : y < x) :
    ∃ r, Collision b 0 e (k+1) r ∧ r.1=(b+1)*x ∧ r.2.2.2=b*y := by
  have hp : 0 < b := by omega
  have px := positive_input (Nat.le_trans (by decide : 2 ≤ 3) hb) hx.1
  have py := positive_input (Nat.le_trans (by decide : 2 ≤ 3) hb) hy.1
  have ax : Allowed b 0 e (k+1) (b*x) := put hk hb he hx.1 (.inl rfl)
  have ay : Allowed b 0 e (k+1) (b*y) := put hk hb he hy.1 (.inl rfl)
  have tx : b*x < (b+1)*x := Nat.mul_lt_mul_of_pos_right (by omega) px
  have ty : b*y < (b+1)*y := Nat.mul_lt_mul_of_pos_right (by omega) py
  have ox := Nat.mul_lt_mul_of_pos_left hlt hp
  have oy := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < b+1)
  rcases Nat.le_total (b*x) ((b+1)*y) with hh|hh
  · exact ⟨((b+1)*x,(b+1)*y,b*x,b*y),⟨hx.2,hy.2,ax,ay,ox,hh,oy,by dsimp; ac_rfl⟩,rfl,rfl⟩
  · exact ⟨((b+1)*x,b*x,(b+1)*y,b*y),⟨hx.2,ax,hy.2,ay,ty,hh,tx,by dsimp; ac_rfl⟩,rfl,rfl⟩

private def decode (b : Nat) (r : Nat × Nat × Nat × Nat) : Nat × Nat :=
  let u := r.1/(b+1)
  let v := r.2.2.2/b
  if u%b=0 then (u/b/b,v/b/b) else (v/b/b,u/b/b)

/-- The tag 00 or 0,e decides which of the two outer words supplied
each input, so distinct ordered pairs yield distinct collisions. -/
theorem tagged (hk : 0 < k) (hb : 3 ≤ b) (hd : 0 < e) (he : e < b)
    (hx : Good b e k x) (hy : Good b e k y) :
    ∃ r, Collision b 0 e (k+3) r ∧ decode b r = (x,y) := by
  have hp : 0 < b := by omega
  have ax := put_zero (by omega) hb he (put_zero hk hb he hx)
  have ay := put_both hk hb he hy
  rcases Nat.lt_or_gt_of_ne (separate hb hd he (b*x) (b*y)) with h|h
  · obtain ⟨r,hr,l,t⟩ := crossing (by omega) hb he ay ax h
    refine ⟨r,hr,?_⟩
    simp only [decode,l,t,Nat.mul_div_cancel_left _ hp,
      Nat.mul_div_cancel_left _ (by omega : 0 < b+1),Nat.mul_add_mod,Nat.mod_eq_of_lt he,
      if_neg (by omega : e ≠ 0),Nat.mul_add_div hp,Nat.div_eq_of_lt he,Nat.add_zero]
  · obtain ⟨r,hr,l,t⟩ := crossing (by omega) hb he ax ay h
    refine ⟨r,hr,?_⟩
    simp only [decode,l,t,Nat.mul_div_cancel_left _ hp,
      Nat.mul_div_cancel_left _ (by omega : 0 < b+1),Nat.mul_mod_right,if_true,
      Nat.mul_add_div hp,Nat.div_eq_of_lt he,Nat.add_zero]

theorem square_lower (hb : 3 ≤ b) (hd : 0 < e) (he : e < b) (n : Nat) :
    fib n * fib n ≤ collisionCount b 0 e (n+4) := by
  classical
  obtain ⟨f,hf,fi⟩ := many hb hd he n
  let m := fib n
  have ex (x : Nat) : ∃ a : Nat, ∀ i, i < m → f i = x → a=i := by
    by_cases hz : ∃ i, i < m ∧ f i = x
    · obtain ⟨i,hi,he⟩ := hz
      exact ⟨i,fun j hj eq => fi i j hi hj (he.trans eq.symm)⟩
    · exact ⟨0,fun j hj eq => (hz ⟨j,hj,eq⟩).elim⟩
  let inv x := Classical.choose (ex x)
  have hi : ∀ i, i < m → inv (f i) = i := fun i h => Classical.choose_spec (ex (f i)) i h rfl
  let read := fun r => m*inv (decode b r).1 + inv (decode b r).2
  have code : Codes (fun a => a < m*m) (collisionCount b 0 e (n+4)) := by
    refine coded_image (codes_count (by omega) (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he) read ?_
    intro a ha
    have hm : 0 < m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ha)
    have h1 := (Nat.div_lt_iff_lt_mul hm).mpr ha
    have h2 := Nat.mod_lt a hm
    obtain ⟨r,hr,eq⟩ := tagged (by omega) hb hd he (hf _ h1) (hf _ h2)
    refine ⟨r,hr,?_⟩
    simp only [read,eq,hi _ h1,hi _ h2,Nat.div_add_mod]
  simpa only [List.length_range] using
    length_le_codes code (List.nodup_range (n:=m*m)) (fun _ h => List.mem_range.mp h)

/-- Comparison with every rational u/v up to the golden ratio. -/
theorem fib_lower (u v : Nat) (hp : u^2 ≤ u*v+v^2) (n : Nat) :
    u^n ≤ v^n * fib (n+1) := by
  match n with
  | 0 => simp [fib]
  | 1 =>
    have h : u ≤ v*2 := by
      by_cases h : u ≤ v*2
      · exact h
      · have hy : v*v ≤ u*v := Nat.mul_le_mul_right _ (by omega)
        have h1 := Nat.mul_lt_mul_of_pos_left (show 2*v < u by omega) (by omega : 0 < u)
        rw [Nat.mul_left_comm u 2] at h1
        rw [Nat.pow_two,Nat.pow_two] at hp
        omega
    simpa [fib] using h
  | n+2 =>
    have y := fib_lower u v hp (n+1)
    have z := fib_lower u v hp n
    calc
      _ = u^n * u^2 := Nat.pow_add u n 2
      _ ≤ u^n * (u*v+v^2) := Nat.mul_le_mul_left _ hp
      _ = u^(n+1)*v + u^n*v^2 := by rw [Nat.mul_add,Nat.pow_succ u n,Nat.mul_assoc]
      _ ≤ v^(n+1)*fib (n+2)*v + v^n*fib (n+1)*v^2 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ y) (Nat.mul_le_mul_right _ z)
      _ = v^(n+2) * fib (n+2+1) := by
        rw [show fib (n+2+1) = fib (n+2) + fib (n+1) by rw [fib], Nat.mul_add,
          Nat.mul_right_comm (v^(n+1)),Nat.mul_right_comm (v^n),← Nat.pow_succ,← Nat.pow_add]
termination_by n

theorem collision_lower (hb : 3 ≤ b) (hd : 0 < e) (he : e < b)
    (u v : Nat) (hp : u^2 ≤ u*v+v^2) (n : Nat) :
    (u^2)^n ≤ 1 * (v^2)^n * collisionCount b 0 e (5+n) := by
  have sq := Nat.pow_le_pow_left (fib_lower u v hp n) 2
  rw [Nat.mul_pow,Nat.pow_right_comm u,Nat.pow_right_comm v,Nat.pow_two (fib _)] at sq
  rw [Nat.one_mul,show 5+n = n+1+4 by omega]
  exact Nat.le_trans sq (Nat.mul_le_mul_left _ (square_lower hb hd he (n+1)))

/-- For every b ≥ 3 and every digit 0 < e < b the lower kth-root
limit is at least φ² for all three counts on the alphabet {0,e}.
This is the rational comparison form, where u² ≤ uv+v² means u/v ≤ φ. -/
theorem golden_lower (hb : 3 ≤ b) (hd : 0 < e) (he : e < b)
    (u v : Nat) (hv : 0 < v) (hp : u^2 ≤ u*v+v^2) :
    RootLower (collisionCount b 0 e) (u^2) (v^2) ∧
    RootLower (fun k => loss (pairs b 0 e k)) (u^2) (v^2) ∧
    RootLower (fun k => ambiguous (pairs b 0 e k)) (u^2) (v^2) := by
  have hpv : 0 < v^2 := Nat.pow_pos hv
  have hc : RootLower (collisionCount b 0 e) (u^2) (v^2) :=
    rootLower_of_tail _ hpv (collision_lower hb hd he u v hp)
  obtain ⟨_,hl,_,ha⟩ := growth_cuts (u:=u^2) (Nat.le_trans (by decide : 2 ≤ 3) hb) hd he hpv
  exact ⟨hc,hl.mp hc,ha.mp hc⟩

end DP.Gen.ZeroRate
