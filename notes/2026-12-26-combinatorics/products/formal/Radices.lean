import Overlap

/- Mixed radices in README.md. We use natural exponents rather than real
   logarithms. For shifts a,b and a list of radices bs, mix a b bs is
   the product obtained by alternating a,b at successive digit positions.
   F = mix d (d+1) bs and G = mix (d+1) d bs. -/
namespace MixedRadices

def size : List Nat → Nat
  | [] => 1
  | c::cs => c * size cs

def geo (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => geo a n + 4^(a*n)

def mix (a b : Nat) : List Nat → Nat
  | [] => 1
  | c::cs => geo a c * mix (b*c) (a*c) cs

theorem geo_add (a n k : Nat) :
    geo a (n+k) = geo a n + 4^(a*n)*geo a k := by
  induction k with
  | zero => simp [geo]
  | succ k ih =>
    rw [← Nat.add_assoc, geo, ih, geo, Nat.mul_add a n, Nat.pow_add,
        Nat.add_assoc, Nat.mul_add]

theorem geo_mul (a c n : Nat) :
    geo a (c*n) = geo a c * geo (a*c) n := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [Nat.mul_succ, geo_add, ih, geo, Nat.mul_add,
        Nat.mul_assoc a c n, Nat.mul_comm (geo a c) (4 ^ (a * (c * n)))]

/-- Identity (4), without any coprimality or distinctness assumptions. -/
theorem exchange (a b : Nat) (cs : List Nat) :
    mix a b cs * mix b a cs = geo a (size cs) * geo b (size cs) := by
  induction cs generalizing a b with
  | nil => simp [mix, size, geo]
  | cons c cs ih =>
    rw [mix, mix, size, geo_mul, geo_mul b c]
    have t := ih (a*c) (b*c)
    calc
      _ = (geo a c * geo b c) * (mix (a*c) (b*c) cs * mix (b*c) (a*c) cs) := by ac_rfl
      _ = _ := by rw [t]; ac_rfl

def Valid (cs : List Nat) : Prop := ∀ c ∈ cs, 2 ≤ c

theorem head_valid {c : Nat} {cs : List Nat} (h : Valid (c :: cs)) :
    2 ≤ c := h c List.mem_cons_self

theorem tail_valid {c : Nat} {cs : List Nat} (h : Valid (c :: cs)) :
    Valid cs := fun d hd => h d (List.mem_cons_of_mem c hd)

theorem size_pos {cs : List Nat} (h : Valid cs) : 0 < size cs := by
  induction cs with
  | nil => exact Nat.zero_lt_one
  | cons c cs ih =>
    have hc := head_valid h
    exact Nat.mul_pos (by omega) (ih (tail_valid h))

theorem geo_pos (a : Nat) {c : Nat} (hc : 0 < c) : 0 < geo a c := by
  cases c with
  | zero => omega
  | succ c =>
    rw [geo]
    exact Nat.add_pos_right _ (Nat.pow_pos (by decide : 0 < 4))

theorem mix_pos (a b : Nat) {cs : List Nat} (h : Valid cs) : 0 < mix a b cs := by
  induction cs generalizing a b with
  | nil => exact Nat.zero_lt_one
  | cons c cs ih =>
    have hc := head_valid h
    exact Nat.mul_pos (geo_pos _ (by omega)) (ih _ _ (tail_valid h))

theorem geo_mod {a r j c : Nat} (h : j ≤ c) (hr : r ≤ a*j) :
    geo a c % 4^r = geo a j % 4^r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have dvd : 4^r ∣ 4^(a*j) * geo a k :=
    Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 4 hr) _
  rw [geo_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd, Nat.add_zero, Nat.mod_mod]

theorem mix_mod (a b r : Nat) {cs : List Nat} (h : Valid cs)
    (ha : r ≤ a) (hb : r ≤ 2*b) :
    mix a b cs % 4^r = 1 % 4^r := by
  induction cs generalizing a b with
  | nil => rfl
  | cons c cs ih =>
    have hc := head_valid h
    have h1 : r ≤ b*c := by
      have := Nat.mul_le_mul_left b hc
      omega
    have h2 : r ≤ 2*(a*c) := by
      have := Nat.mul_le_mul_left a hc
      omega
    have g := geo_mod (a:=a) (r:=r) (show 1 ≤ c by omega) (by omega)
    have j : geo a 1 = 1 := by simp [geo]
    rw [mix, Nat.mul_mod, ih _ _ (tail_valid h) h1 h2, g, j,
        ← Nat.mul_mod, Nat.one_mul]

/-- The first unoccupied low-radix slot detects a change of radix. -/
theorem head_mod {a b c : Nat} {cs : List Nat} (h : Valid (c :: cs))
    (ha : 0 < a) (hab : a < b) :
    mix a b (c :: cs) % 4^(a*c+1) = geo a c % 4^(a*c+1) := by
  have hc := head_valid h
  have h1 := Nat.mul_lt_mul_of_pos_right hab (show 0 < c by omega)
  have h2 := Nat.mul_pos ha (show 0 < c by omega)
  rw [mix, Nat.mul_mod, mix_mod (b*c) (a*c) (a*c+1) (tail_valid h) h1 (by omega),
      ← Nat.mul_mod, Nat.mul_one]

theorem mod_shift (v n : Nat) :
    n % 4^(v+1) ≠ (n + 4^v) % 4^(v+1) := by
  intro e
  let M := 4^(v+1)
  have a := Nat.mod_add_div n M
  have b := Nat.mod_add_div (n+4^v) M
  change n % M = (n+4^v) % M at e
  have t : 4^v + M*(n/M) = M*((n+4^v)/M) := by omega
  have dvd : M ∣ 4^v := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right M (n/M))).mpr
    rw [t]
    apply Nat.dvd_mul_right
  have h : 0 < 4^v := Nat.pow_pos (by decide)
  have lim := Nat.le_of_dvd h dvd
  unfold M at lim
  rw [Nat.pow_succ] at lim
  omega

theorem short_mod {a b c j : Nat} {cs : List Nat} (h : Valid (c :: cs))
    (ha : 0 < a) (hab : a < b) (hj : j < c) :
    mix a b (c :: cs) % 4^(a*j+1) = (geo a j + 4^(a*j)) % 4^(a*j+1) := by
  have h1 : a*j+1 ≤ a*(j+1) := by rw [Nat.mul_succ]; omega
  have h2 := Nat.mul_le_mul_left a (show j+1 ≤ c from hj)
  have dvd := Nat.pow_dvd_pow 4 (show a*j+1 ≤ a*c+1 by omega)
  rw [← Nat.mod_mod_of_dvd (mix a b (c :: cs)) dvd, head_mod h ha hab,
      Nat.mod_mod_of_dvd _ dvd, geo_mod hj h1, geo]

theorem different_heads {a b c d : Nat} {cs ds : List Nat}
    (hc : Valid (c :: cs)) (hd : Valid (d :: ds))
    (ha : 0 < a) (hab : a < b) (hlt : c < d) :
    mix a b (c :: cs) ≠ mix a b (d :: ds) := by
  intro e
  have t := head_mod hc ha hab
  rw [e, short_mod hd ha hab hlt] at t
  exact mod_shift _ _ t.symm

theorem different_colors {a b c : Nat} {cs ds : List Nat}
    (hc : Valid (c :: cs)) (hd : Valid ds)
    (ha : 0 < a) (hab : a < b) :
    mix a b (c :: cs) ≠ mix b a ds := by
  intro e
  have t := short_mod hc ha hab (show 1 < c from head_valid hc)
  have g : geo a 1 = 1 := by simp [geo]
  rw [e, mix_mod b a (a*1+1) hd (by omega) (by omega), g, Nat.mul_one] at t
  exact mod_shift _ _ t

theorem pair_inj {a b : Nat} {cs ds : List Nat}
    (hc : Valid cs) (hd : Valid ds)
    (ha : 0 < a) (hab : a < b)
    (e : mix a b cs = mix a b ds) (e' : mix b a cs = mix b a ds) : cs = ds := by
  induction cs generalizing a b ds with
  | nil =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      exact False.elim (different_colors hd (ds:=[]) (by simp [Valid]) ha hab e.symm)
  | cons c cs ih =>
    cases ds with
    | nil =>
      exact False.elim (different_colors hc (ds:=[]) (by simp [Valid]) ha hab e)
    | cons d ds =>
      rcases Nat.lt_trichotomy c d with h | h | h
      · exact False.elim (different_heads hc hd ha hab h e)
      · subst d
        have h2 := head_valid hc
        have cp : 0 < c := by omega
        rw [mix, mix] at e e'
        have u := Nat.mul_left_cancel (geo_pos a cp) e
        have v := Nat.mul_left_cancel (geo_pos b cp) e'
        have r := ih (tail_valid hc) (tail_valid hd) (Nat.mul_pos ha cp)
          (Nat.mul_lt_mul_of_pos_right hab cp) v u
        rw [r]
      · exact False.elim (different_heads hd hc ha hab h e.symm)

/-- For fixed m, the first factor determines the ordered factorization.
    Different first colors have already been separated in different_colors. -/
theorem first_inj {a b : Nat} {cs ds : List Nat}
    (hc : Valid cs) (hd : Valid ds)
    (ha : 0 < a) (hab : a < b) (hs : size cs = size ds)
    (e : mix a b cs = mix a b ds) : cs = ds := by
  have f := exchange a b cs
  rw [hs, ← exchange a b ds, e] at f
  exact pair_inj hc hd ha hab e (Nat.mul_left_cancel (mix_pos a b hd) f)

#print axioms exchange
#print axioms different_colors
#print axioms first_inj

end MixedRadices

namespace MixedRadices

def choose (a b : Nat) (swap : Bool) (cs : List Nat) :=
  if swap then mix b a cs else mix a b cs

/-- The whole letter, including its initial color, is recovered from F. -/
theorem recover {a b : Nat} {cs ds : List Nat}
    (hc : Valid cs) (hd : Valid ds) (ha : 0 < a) (hab : a < b)
    (hs : size cs = size ds) (hm : 1 < size cs)
    (x y : Bool) (e : choose a b x cs = choose a b y ds) :
    x = y ∧ cs = ds := by
  cases x <;> cases y <;> simp [choose] at e ⊢
  · exact first_inj hc hd ha hab hs e
  · cases cs with
    | nil => simp [size] at hm
    | cons c cs => exact False.elim (different_colors hc hd ha hab e)
  · rw [hs] at hm
    cases ds with
    | nil => simp [size] at hm
    | cons d ds => exact False.elim (different_colors hd hc ha hab e.symm)
  · have f := exchange b a cs
    rw [hs, ← exchange b a ds, e] at f
    exact pair_inj hc hd ha hab (Nat.mul_left_cancel (mix_pos b a hd) f) e

#print axioms recover
end MixedRadices

namespace DigitOverlap
open Digit

/- The two incoming words may have different lengths. This is needed
   for the induction on a list of gaps between copies. -/
def glued (l : Nat) (i j : Word) :=
  front l i ++ (run (l+1) two ++ (three :: (j ++ run (l+1) three)))

theorem glued_value (l : Nat) (i j : Word) :
    val (glued l i j) =
    val (input l i) + 4 ^ (front l i).length * val (input l j) := by
  unfold glued
  rw [val_append, join_carry, Nat.mul_add, ← Nat.add_assoc]
  have ell : low l ++ (two :: (j ++ run (l+1) three)) = input l j := by
    simp [input, front, List.append_assoc]
  rw [ell]
  exact congrArg (· + 4^(front l i).length * val (input l j))
    (val_append (front l i) (run (l+1) three)).symm

def seam (l r : Nat) : Word := run r three ++ run (l+1) two ++ [three] ++ run r two

theorem glued_frame (l r : Nat) (u v : Word) :
    glued l (inside r u) (inside r v) =
    frame (l+1+r) (u ++ seam l r ++ v) := by
  have ta : run (l+1+r) two = run l two ++ [two] ++ run r two := by
    rw [run_add, run_add l 1 two]
    rfl
  have tb : run (l+1+r) three = run r three ++ run (l+1) three := by
    rw [Nat.add_comm (l+1), run_add]
  simp [glued, front, low, inside, seam, frame, ta, tb, List.append_assoc]

theorem glue_two (h s : Nat) (u v : Word) (hs : s ≤ h) :
    let x := frame h u
    let y := frame h v
    let d := x.length - s
    ∃ mid : Word,
      let z := frame h (u ++ mid ++ v)
      val z = val x + 4^d * val y ∧
      z.length = d + y.length ∧ twos z = twos x + twos y := by
  dsimp only
  cases s with
  | zero =>
    refine ⟨run h three ++ [three] ++ run h two, ?_⟩
    have hu : frame h (u ++ (run h three ++ [three] ++ run h two) ++ v) =
        frame h u ++ frame h v := by simp [frame,List.append_assoc]
    rw [hu, Nat.sub_zero, val_append, List.length_append, twos_append]
    exact ⟨rfl,rfl,rfl⟩
  | succ l =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hs
    refine ⟨seam l r, ?_, ?_, ?_⟩
    · rw [← glued_frame, ← input_frame, ← input_frame, glued_value]
      have len : (input l (inside r u)).length - (l+1) = (front l (inside r u)).length := by
        simp [input, run]
      rw [len]
    · simp [frame, run, seam]
      <;> omega
    · simp only [frame, seam, twos_append, twos, (twos_run _).1, (twos_run _).2]
      omega

/-- Overlap depths determine the positive consecutive gaps L-s. -/
def gapsSpan (L : Nat) : List Nat → Nat
  | [] => 0
  | s::ss => L-s + gapsSpan L ss

/-- 1 + 4^e₁ + 4^e₂ + ... with eᵢ the partial sums of the gaps. -/
def multiplier (L : Nat) : List Nat → Nat
  | [] => 1
  | s::ss => 1 + 4^(L-s) * multiplier L ss

/-- The gluing lemma of README.md, for any number of copies.
    The middle of the result starts and ends with the initial middle.
    In particular, a nonempty middle preserves both boundary digits. -/
theorem glue_many (h : Nat) (v : Word) (ss : List Nat) (hs : ∀ s ∈ ss, s ≤ h) :
    let x := frame h v
    ∃ w : Word,
      let z := frame h w
      val z = multiplier x.length ss * val x ∧
      z.length = x.length + gapsSpan x.length ss ∧
      twos z = (ss.length+1)*twos x ∧
      (∃ a, w = v ++ a) ∧ (∃ b, w = b ++ v) := by
  dsimp only
  induction ss with
  | nil =>
    refine ⟨v, ?_⟩
    simp [multiplier, gapsSpan]
  | cons s ss ih =>
    have hhead := hs s List.mem_cons_self
    have htail : ∀ d ∈ ss, d ≤ h := fun d hd => hs d (List.mem_cons_of_mem _ hd)
    obtain ⟨w, valw, lenw, twosw, _, b, hb⟩ := ih htail
    obtain ⟨mid, valz, lenz, twosz⟩ := glue_two h s v w hhead
    refine ⟨v ++ mid ++ w, ?_, ?_, ?_, ?_, ?_⟩
    · rw [valz, valw, multiplier, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    · rw [lenz, lenw, gapsSpan]
      omega
    · rw [twosz, twosw, List.length_cons, Nat.succ_mul (ss.length+1), Nat.add_comm]
    · exact ⟨mid ++ w, List.append_assoc _ _ _⟩
    · exact ⟨v ++ mid ++ b, by rw [hb, List.append_assoc (v ++ mid) b]⟩

#print axioms glue_two
#print axioms glue_many
end DigitOverlap

namespace MixedRadices

/- Expanding the mixed product into adjusted consecutive gaps. -/
def gval : List Nat → Nat
  | [] => 1
  | g::gs => 1 + 4^g * gval gs

def amount (a b : Nat) : List Nat → Nat
  | [] => 0
  | c::cs => a*(c-1) + amount (b*c) (a*c) cs

def adjust (a l : Nat) : List Nat → List Nat
  | [] => List.replicate l a
  | g::gs => List.replicate l a ++ ((g-a*l) :: adjust a l gs)

theorem rep_val (a l : Nat) (gs : List Nat) :
    gval (List.replicate l a ++ gs) = geo a l + 4^(a*l) * gval gs := by
  induction l with
  | zero => simp [geo]
  | succ l ih =>
    have hi := geo_add a 1 l
    rw [Nat.add_comm 1 l, Nat.mul_one, show geo a 1 = 1 by simp [geo]] at hi
    rw [List.replicate_succ, List.cons_append, gval, ih, hi, Nat.mul_succ,
        Nat.add_comm (a*l) a, Nat.pow_add, Nat.mul_add, Nat.add_assoc,
        Nat.mul_assoc]

theorem rep_sum (a l : Nat) (gs : List Nat) :
    (List.replicate l a ++ gs).sum = a*l + gs.sum := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ, List.cons_append, List.sum_cons, ih, Nat.mul_succ]
    omega

theorem adjust_val (a l : Nat) (gs : List Nat)
    (h : ∀ g ∈ gs, a*l ≤ g) :
    gval (adjust a l gs) = geo a (l+1) * gval gs ∧
    (adjust a l gs).sum = a*l + gs.sum ∧
    (adjust a l gs).length+1 = (l+1)*(gs.length+1) := by
  induction gs with
  | nil =>
    have e := rep_val a l []
    have s := rep_sum a l []
    simp [gval] at e
    simp at s
    simp [adjust, e, s, gval, geo]
  | cons g gs ih =>
    obtain ⟨v,s,len⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h1 := h g List.mem_cons_self
    refine ⟨?_,?_,?_⟩
    · rw [adjust, rep_val, gval, v, gval, Nat.mul_add, Nat.mul_one,
          ← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.pow_add,
          Nat.add_sub_of_le h1]
      rw [← show geo a (l+1) = geo a l + 4^(a*l) from rfl,
          Nat.mul_add, Nat.mul_one]
      ac_rfl
    · rw [adjust, rep_sum, List.sum_cons, s, List.sum_cons]
      omega
    · rw [adjust, List.length_append, List.length_replicate,
          List.length_cons, List.length_cons, Nat.mul_succ _ (gs.length+1)]
      omega

def Bounded (D E : Nat) (gs : List Nat) : Prop :=
  ∀ g ∈ gs, D ≤ g+E ∧ g ≤ D+E

theorem in_adjust {a l x : Nat} {gs : List Nat} (h : x ∈ adjust a l gs) :
    x = a ∨ ∃ g ∈ gs, x = g - a*l := by
  induction gs with
  | nil => exact Or.inl (List.eq_of_mem_replicate h)
  | cons g gs ih =>
    rw [adjust, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · exact Or.inr ⟨g, List.mem_cons_self, h⟩
    · rcases ih h with h | ⟨y,hy,e⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, e⟩

theorem adjust_bounded {a D P l E : Nat} {gs : List Nat}
    (hl : 1 ≤ l) (hd : P*l + E ≤ D)
    (ha : D ≤ a) (ha' : a ≤ D+P)
    (hg : Bounded (D*(l+1)) E gs) :
    (∀ g ∈ gs, a*l ≤ g) ∧ Bounded D (P*l + E) (adjust a l gs) := by
  have a1 := Nat.mul_le_mul_right l ha
  have a2 := Nat.mul_le_mul_right l ha'
  rw [Nat.add_mul] at a2
  have p1 := Nat.le_mul_of_pos_right P hl
  rw [Nat.mul_succ] at hg
  constructor
  · intro g h
    have := hg g h
    omega
  · intro x hx
    rcases in_adjust hx with e | ⟨g,h,rfl⟩
    · omega
    · have := hg g h
      omega

theorem size_step (l : Nat) {cs : List Nat} (hc : Valid cs) :
    size ((l+1)::cs) - 1 = l + (l+1)*(size cs-1) := by
  have h := size_pos hc
  have h1 := Nat.le_mul_of_pos_right (l+1) h
  rw [size, Nat.mul_sub, Nat.mul_one]
  omega

theorem expand (D P a b : Nat) (cs : List Nat) (hc : Valid cs)
    (ha : D ≤ a) (ha' : a ≤ D+P) (hb : D ≤ b) (hb' : b ≤ D+P)
    (hd : P*(size cs-1) ≤ D) :
    ∃ gs : List Nat, gval gs = mix a b cs ∧ gs.sum = amount a b cs ∧
      gs.length + 1 = size cs ∧ Bounded D (P*(size cs-1)) gs := by
  induction cs generalizing a b D P with
  | nil =>
    refine ⟨[], rfl, rfl, rfl, ?_⟩
    simp [Bounded]
  | cons c cs ih =>
    have h2 := head_valid hc
    have ht := tail_valid hc
    cases c with
    | zero => omega
    | succ l =>
      rw [size_step l ht, Nat.mul_add, ← Nat.mul_assoc] at hd
      have h3 := Nat.le_mul_of_pos_right D (show 0 < l+1 by omega)
      have h4 := Nat.mul_le_mul_right (l+1) ha'
      have h5 := Nat.mul_le_mul_right (l+1) hb'
      rw [Nat.add_mul] at h4 h5
      obtain ⟨gs, v, s, len, bd⟩ :=
        ih (D*(l+1)) (P*(l+1)) (b*(l+1)) (a*(l+1)) ht
          (Nat.mul_le_mul_right _ hb) h5 (Nat.mul_le_mul_right _ ha) h4 (by omega)
      obtain ⟨lb, ok⟩ := adjust_bounded (l:=l) (by omega) hd ha ha' bd
      obtain ⟨v',s',len'⟩ := adjust_val a l gs lb
      refine ⟨adjust a l gs, ?_, ?_, ?_, ?_⟩
      · rw [v', v, mix]
      · rw [s', s, amount, Nat.add_sub_cancel]
      · rw [len', len, size]
      · rw [size_step l ht, Nat.mul_add, ← Nat.mul_assoc]
        exact ok

#print axioms expand

theorem amount_add (a b c d : Nat) (cs : List Nat) :
    amount (a+c) (b+d) cs = amount a b cs + amount c d cs := by
  induction cs generalizing a b c d with
  | nil => rfl
  | cons x cs ih =>
    simp only [amount, Nat.add_mul]
    rw [ih]
    ac_rfl

theorem amount_diag (a : Nat) {cs : List Nat} (hc : Valid cs) :
    amount a a cs = a * (size cs-1) := by
  induction cs generalizing a with
  | nil => simp [amount, size]
  | cons c cs ih =>
    have h2 := head_valid hc
    have ht := tail_valid hc
    cases c with
    | zero => omega
    | succ l =>
      rw [amount, ih _ ht, size_step l ht, Nat.mul_add a l ((l+1)*(size cs-1)),
          Nat.mul_assoc, Nat.add_sub_cancel]

theorem weight_pair {cs : List Nat} (hc : Valid cs) :
    amount 0 1 cs + amount 1 0 cs = size cs-1 := by
  rw [← amount_add]
  exact (amount_diag 1 hc).trans (Nat.one_mul _)

theorem amount_split (d a b : Nat) {cs : List Nat} (hc : Valid cs) :
    amount (d+a) (d+b) cs = d*(size cs-1) + amount a b cs := by
  rw [amount_add, amount_diag d hc]

theorem weight_recursion (b c : Nat) (cs : List Nat) :
    amount 0 1 (b::c::cs) = b*(c-1) + amount 0 (b*c) cs := by
  simp [amount]

open DigitOverlap

def depths (L : Nat) (gs : List Nat) := gs.map (fun g => L-g)

theorem translate (L : Nat) (gs : List Nat) (h : ∀ g ∈ gs, g ≤ L) :
    multiplier L (depths L gs) = gval gs ∧
    gapsSpan L (depths L gs) = gs.sum := by
  induction gs with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    have hg := h g List.mem_cons_self
    obtain ⟨v,s⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    have h1 : depths L (g::gs) = (L-g)::depths L gs := rfl
    rw [h1, multiplier, gapsSpan, List.sum_cons, gval, v, s,
        show L - (L-g) = g by omega]
    exact ⟨rfl,rfl⟩

theorem bounded_glue {D E : Nat} (h : Nat) (v : Word) (gs : List Nat)
    (hb : Bounded D E gs) (hu : D+E ≤ (frame h v).length)
    (hl : (frame h v).length + E ≤ D+h) :
    let x := frame h v
    ∃ w : Word,
      let z := frame h w
      val z = gval gs * val x ∧
      z.length = x.length + gs.sum ∧
      twos z = (gs.length+1)*twos x ∧
      (∃ a, w = v ++ a) ∧ (∃ b, w = b ++ v) := by
  have hg : ∀ g ∈ gs, g ≤ (frame h v).length :=
    fun g hg => Nat.le_trans (hb g hg).2 hu
  have hs : ∀ s ∈ depths (frame h v).length gs, s ≤ h := by
    intro s hs
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hs
    have := hb g hg
    omega
  obtain ⟨a,b⟩ := translate _ gs hg
  have r := glue_many h v _ hs
  dsimp only at r
  rw [a,b, show (depths (frame h v).length gs).length = gs.length by simp [depths]] at r
  exact r

/-- A mixed step is a valid base-4 multiplication. The parameters
    (a,b) can be (0,1) for F or (1,0) for G. The two end markers,
    exact length and number of twos are all certified at once. -/
theorem radix_step (h d a b : Nat) (v : Word) (cs : List Nat)
    (hc : Valid cs) (ha : a ≤ 1) (hb : b ≤ 1)
    (hd : size cs - 1 < d)
    (hu : d + (size cs - 1) ≤ (frame h v).length)
    (hl : (frame h v).length + (size cs - 1) ≤ d + h) :
    let x := frame h v
    ∃ w : Word,
      let z := frame h w
      val z = mix (d+a) (d+b) cs * val x ∧
      z.length = x.length + (d*(size cs-1) + amount a b cs) ∧
      twos z = size cs * twos x ∧
      (∃ left, w = v ++ left) ∧ (∃ right, w = right ++ v) := by
  obtain ⟨gs,gv,ga,glen,gb⟩ := expand d 1 (d+a) (d+b) cs hc
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [Nat.one_mul] at gb
  have r := bounded_glue h v gs gb hu hl
  dsimp only at r
  rw [gv,ga,glen,amount_split _ _ _ hc] at r
  exact r

#print axioms weight_pair
#print axioms radix_step
end MixedRadices

namespace MixedRadices

theorem geo_mono {a b : Nat} (hab : a ≤ b) (n : Nat) :
    geo a n ≤ geo b n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [geo, geo]
    exact Nat.add_le_add ih
      (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.mul_le_mul_right n hab))

theorem mix_upper {a b D : Nat} (ha : a ≤ D) (hb : b ≤ D) (cs : List Nat) :
    mix a b cs ≤ geo D (size cs) := by
  induction cs generalizing a b D with
  | nil => simp [mix,size,geo]
  | cons c cs ih =>
    rw [mix, size, geo_mul]
    exact Nat.mul_le_mul (geo_mono ha c)
      (ih (Nat.mul_le_mul_right c hb) (Nat.mul_le_mul_right c ha))

theorem geo_upper (d n : Nat) :
    geo (d+1) n < 4^((d+1)*(n-1)+1) := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    cases n with
    | zero => simp [geo]
    | succ k =>
      rw [geo, Nat.add_sub_cancel]
      rw [Nat.add_sub_cancel] at ih
      have he : (d+1)*k+1 ≤ (d+1)*(k+1) := by rw [Nat.mul_succ]; omega
      have t := Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide : 0 < 4) he)
      rw [Nat.pow_succ 4 ((d+1)*(k+1))]
      omega

def letter (d : Nat) (opt : Bool × List Nat) : Nat :=
  choose d (d+1) opt.1 opt.2

theorem letter_upper (d : Nat) (opt : Bool × List Nat) :
    letter d opt < 4^((d+1)*(size opt.2-1)+1) := by
  apply Nat.lt_of_le_of_lt _ (geo_upper _ _)
  rcases opt with ⟨swap,cs⟩
  cases swap <;> simp [letter,choose] <;> apply mix_upper <;> omega

theorem letter_pos (d : Nat) (opt : Bool × List Nat) (h : Valid opt.2) :
    0 < letter d opt := by
  rcases opt with ⟨swap,cs⟩
  cases swap <;> simp [letter,choose] <;> exact mix_pos _ _ h

theorem letter_low (d r : Nat) (opt : Bool × List Nat)
    (h : Valid opt.2) (hr : r ≤ d) :
    letter d opt % 4^r = 1 % 4^r := by
  rcases opt with ⟨swap,cs⟩
  cases swap <;> simp [letter,choose] <;> apply mix_mod _ _ _ h <;> omega

abbrev Schedule := List (Nat × Nat)
abbrev Choices := List (Bool × List Nat)

def Scheduled : Schedule → Choices → Prop
  | [], [] => True
  | (d,m)::tail, opt::opts =>
      Valid opt.2 ∧ size opt.2 = m ∧ 1 < m ∧ 0 < d ∧
      (∀ p ∈ tail, (d+1)*(m-1) < p.1) ∧ Scheduled tail opts
  | _, _ => False

def output : Schedule → Choices → Nat
  | (d,_)::tail, opt::opts => letter d opt * output tail opts
  | _, _ => 1

theorem output_low (r : Nat) (s : Schedule) (x : Choices)
    (hs : Scheduled s x) (hr : ∀ p ∈ s, r ≤ p.1) :
    output s x % 4^r = 1 % 4^r := by
  induction s generalizing x with
  | nil => cases x <;> rfl
  | cons p s ih =>
    obtain ⟨d,m⟩ := p
    cases x with
    | nil => rfl
    | cons opt x =>
      obtain ⟨hc,_,_,_,_,ht⟩ := hs
      have hd : r ≤ d := hr (d,m) List.mem_cons_self
      have ht' := ih x ht (fun q hq => hr q (List.mem_cons_of_mem _ hq))
      rw [output, Nat.mul_mod, ht', ← Nat.mul_mod, Nat.mul_one, letter_low _ _ _ hc hd]

#print axioms output_low

theorem output_head (d m : Nat) (s : Schedule) (opt : Bool × List Nat)
    (x : Choices) (hs : Scheduled ((d,m)::s) (opt::x)) :
    output ((d,m)::s) (opt::x) % 4^((d+1)*(m-1)+1) = letter d opt := by
  obtain ⟨_,hm,_,_,hgap,ht⟩ := hs
  have ht' := output_low ((d+1)*(m-1)+1) s x ht hgap
  have hu := letter_upper d opt
  rw [hm] at hu
  rw [output, Nat.mul_mod, ht', ← Nat.mul_mod, Nat.mul_one, Nat.mod_eq_of_lt hu]

/-- The product of all the F's in one fixed schedule determines
    the entire sequence of letters whenever successive exponent
    blocks have disjoint ranges as in (8). -/
theorem schedule_injective (s : Schedule) (x y : Choices)
    (hx : Scheduled s x) (hy : Scheduled s y)
    (e : output s x = output s y) : x = y := by
  induction s generalizing x y with
  | nil =>
    cases x <;> cases y <;> simp_all [Scheduled]
  | cons p s ih =>
    obtain ⟨d,m⟩ := p
    cases x with
    | nil => simp [Scheduled] at hx
    | cons a x =>
      cases y with
      | nil => simp [Scheduled] at hy
      | cons b y =>
        obtain ⟨u,cs⟩ := a
        obtain ⟨v,ds⟩ := b
        have h := output_head d m s (u,cs) x hx
        rw [e, output_head d m s (v,ds) y hy] at h
        obtain ⟨hc,hmc,h2,hd,_,ht⟩ := hx
        obtain ⟨hd',hmd,_,_,_,ht'⟩ := hy
        obtain ⟨rfl,rfl⟩ := recover hc hd' hd (Nat.lt_succ_self d)
          (hmc.trans hmd.symm) (hmc.symm ▸ h2) u v h.symm
        rw [output, output] at e
        have r := ih x y ht ht' (Nat.mul_left_cancel (letter_pos d (u,cs) hc) e)
        rw [r]

#print axioms schedule_injective
end MixedRadices
