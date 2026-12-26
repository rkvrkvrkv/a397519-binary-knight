import Std
/- Finite part of the proof of the anti-concentration lemma.
   No real analysis library is required. The potential is integer-valued:
   applications use P n = floor (n ^ beta), with P 0 = 0. -/
namespace MixedWeights

abbrev Word := List Nat
abbrev Pair := Nat × Nat

def vol : Word → Nat
 | [] => 1
 | b :: t => b * vol t

def wt : Word → Nat
 | [] => 0
 | [_] => 0
 | b :: c :: t => b*(c-1) + b*c*wt t

def key : Word → Pair
 | b :: c :: _ => (b,c)
 | _ => (0,0)

def Valid (x : Word) : Prop := ∀ b ∈ x, 2 ≤ b

theorem positive {x : Word} (h : Valid x) : 0 < vol x := by
  induction x with
  | nil => exact Nat.zero_lt_one
  | cons a t ih =>
    have ha := h a (by simp)
    exact Nat.mul_pos (by omega) (ih (fun b hb => h b (by simp [hb])))

theorem weight_zero {x : Word} (h : Valid x) (hw : wt x = 0) :
    x = if vol x = 1 then [] else [vol x] := by
  match x with
  | [] => simp [vol]
  | [b] =>
    have hb := h b (by simp)
    simp [vol, show b ≠ 1 by omega]
  | b :: c :: t =>
    have hb := h b (by simp)
    have hc := h c (by simp)
    have z : 0 < b*(c-1) := Nat.mul_pos (by omega) (by omega)
    simp only [wt] at hw
    omega

theorem decompose {x : Word} {w : Nat} (hw : wt x = w) (hp : 0 < w) :
    x = (key x).1 :: (key x).2 :: x.drop 2 := by
  match x with
  | [] | [_] => simp [wt] at hw ; omega
  | _ :: _ :: _ => rfl

theorem disjoint {x y : Word} (hx : key x = (2,2))
    (hy : key y = (4,2)) : wt x ≠ wt y := by
  match x, y with
  | b :: c :: u, d :: e :: v =>
    simp [key] at hx hy
    simp [wt, hx.1, hx.2, hy.1, hy.2]
    omega
  | [], _ | [_], _ => simp [key] at hx
  | _, [] | _, [_] => simp [key] at hy

def uniq : List Pair → List Pair
 | [] => []
 | p :: t => if p ∈ uniq t then uniq t else p :: uniq t

@[simp] theorem uniq_mem (p : Pair) (s : List Pair) :
    p ∈ uniq s ↔ p ∈ s := by
  induction s generalizing p with
  | nil => simp [uniq]
  | cons q t ih =>
    rw [uniq]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun z => z.elim (fun eq => eq.symm ▸ ((ih q).mp h)) id⟩
    · simp [ih]

theorem uniq_nodup (s : List Pair) : (uniq s).Nodup := by
  induction s with
  | nil => simp [uniq]
  | cons q t ih =>
    rw [uniq]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, ih⟩
def fiber (xs : List Word) (p : Pair) : List Word :=
  xs.filter (fun x => decide (key x = p))

@[simp] theorem mem_fiber {x : Word} {xs : List Word} {p : Pair} :
    x ∈ fiber xs p ↔ x ∈ xs ∧ key x = p := by simp [fiber]

def total (s : List Pair) (f : Pair → Nat) := (s.map f).sum

theorem mono (s : List Pair) {f g : Pair → Nat} (h : ∀ p ∈ s, f p ≤ g p) :
    total s f ≤ total s g := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons p t ih =>
    simp only [total, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

theorem grow (s : List Pair) (x : Word) (xs : List Word) (h : key x ∈ s) :
    total s (fun p => (fiber xs p).length) + 1 ≤
    total s (fun p => (fiber (x::xs) p).length) := by
  induction s with
  | nil => simp at h
  | cons p t ih =>
    have mt : total t (fun q => (fiber xs q).length) ≤
        total t (fun q => (fiber (x::xs) q).length) := by
      apply mono
      intro q _
      by_cases e : key x = q <;> simp [fiber, e]
    simp only [total, List.map_cons, List.sum_cons] at mt ⊢
    by_cases e : key x = p
    · simp [fiber, e] at mt ⊢
      omega
    · have h' := ih ((List.mem_cons.mp h).resolve_left e)
      simp [total, fiber, e] at h' ⊢
      omega

theorem cover (s : List Pair) (xs : List Word) (h : ∀ x ∈ xs, key x ∈ s) :
    xs.length ≤ total s (fun p => (fiber xs p).length) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x t ih =>
    exact Nat.le_trans (Nat.succ_le_succ (ih fun a ha => h a (by simp [ha])))
      (grow s x t (h x (by simp)))

def Potential (P : Nat → Nat) : Prop :=
  (∀ n, 0 < n → 1 ≤ P n) ∧
  ∀ (m : Nat) (s : List Pair), s.Nodup →
    (∀ p ∈ s, 2 ≤ p.1 ∧ 2 ≤ p.2) →
    ¬ ((2,2) ∈ s ∧ (4,2) ∈ s) →
    total s (fun p => P (m / (p.1 * p.2))) ≤ P m

theorem concentration (P : Nat → Nat) (pot : Potential P)
    (m w : Nat) (xs : List Word) (nd : xs.Nodup)
    (all : ∀ x ∈ xs, Valid x ∧ vol x = m ∧ wt x = w) :
    xs.length ≤ P m := by
  induction m using Nat.strongRecOn generalizing w xs with
  | ind m ih =>
    by_cases hw : w = 0
    · have eq : ∀ x ∈ xs, x = if m = 1 then [] else [m] := by
        intro x hx
        obtain ⟨hv,hm,he⟩ := all x hx
        rw [← hm]
        exact weight_zero hv (he.trans hw)
      match xs with
      | [] => exact Nat.zero_le _
      | [a] =>
        obtain ⟨hv,hm,_⟩ := all a (by simp)
        exact pot.1 _ (hm ▸ positive hv)
      | a :: b :: t =>
        have e := (eq a (by simp)).trans (eq b (by simp)).symm
        exact False.elim ((List.nodup_cons.mp nd).1 (by simp [e]))
    have hp : 0 < w := by omega
    let s := uniq (xs.map key)
    have mem : ∀ p, p ∈ s ↔ ∃ x ∈ xs, key x = p := by
      intro p
      simp [s]
    have large : ∀ p ∈ s, 2 ≤ p.1 ∧ 2 ≤ p.2 := by
      intro p hh
      obtain ⟨x,hx,rfl⟩ := (mem p).mp hh
      obtain ⟨hv,_,he⟩ := all x hx
      rw [decompose he hp] at hv
      exact ⟨hv _ (by simp),hv _ (by simp)⟩
    have exc : ¬ ((2,2) ∈ s ∧ (4,2) ∈ s) := by
      rintro ⟨h1,h2⟩
      obtain ⟨x,hx,ex⟩ := (mem _).mp h1
      obtain ⟨y,hy,ey⟩ := (mem _).mp h2
      exact disjoint ex ey ((all x hx).2.2.trans (all y hy).2.2.symm)
    apply Nat.le_trans (cover s xs (fun x hx => (mem _).mpr ⟨x,hx,rfl⟩))
    apply Nat.le_trans _ (pot.2 m s (uniq_nodup _) large exc)
    apply mono
    intro p hh
    obtain ⟨b,c⟩ := p
    have ⟨hb,hc⟩ : 2 ≤ b ∧ 2 ≤ c := large _ hh
    have hbc : 1 < b*c := Nat.lt_of_lt_of_le (by decide : 1 < 2*2)
      (Nat.mul_le_mul hb hc)
    have pos : 0 < b*c := by omega
    obtain ⟨r,hr,_⟩ := (mem _).mp hh
    have hm : 0 < m := (all r hr).2.1 ▸ positive (all r hr).1
    let ys := fiber xs (b,c)
    have de : ∀ x ∈ ys, x = b :: c :: x.drop 2 := by
      intro x hx
      obtain ⟨hx',he⟩ := mem_fiber.mp hx
      have ex := decompose (all x hx').2.2 hp
      rw [he] at ex
      exact ex
    have nd' : (ys.map (fun x => x.drop 2)).Nodup := by
      apply List.pairwise_map.mpr
      have n : ys.Nodup := nd.sublist List.filter_sublist
      refine List.Pairwise.imp_of_mem ?_ n
      intro x y hx hy neq cut
      apply neq
      exact (de x hx).trans ((congrArg (fun t => b :: c :: t) cut).trans (de y hy).symm)
    have sub : ∀ z ∈ ys.map (fun x => x.drop 2), Valid z ∧
        vol z = m/(b*c) ∧ wt z = (w-b*(c-1))/(b*c) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      obtain ⟨hv,hm',he⟩ := all x (mem_fiber.mp hx).1
      rw [de x hx] at hv hm' he
      simp only [vol,wt,← Nat.mul_assoc] at hm' he
      refine ⟨fun a ha => hv a (by simp [ha]), ?_, ?_⟩
      · exact (Nat.div_eq_of_eq_mul_right pos hm'.symm).symm
      · apply Eq.symm
        apply Nat.div_eq_of_eq_mul_right pos
        omega
    have step := ih (m/(b*c)) (Nat.div_lt_self hm hbc) _ _ nd' sub
    rw [List.length_map] at step
    exact step

#print axioms concentration
end MixedWeights

