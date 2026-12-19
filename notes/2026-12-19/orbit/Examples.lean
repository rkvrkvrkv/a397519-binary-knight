import Overlap

/-! Exact positive and negative examples. All finite checks use the kernel. -/

namespace Overlap.Examples

def bitWeight (x y i : Nat) : Nat := if x.testBit i = y.testBit i then 9 else 1

/-- BSC(1/10) on three bits, denominator 1000. -/
def bsc (x y : Nat) : Nat := bitWeight x y 0 * bitWeight x y 1 * bitWeight x y 2

def U : List Nat := [1,2,4]
def out : List Nat := List.range 8

/-- Every part has weight 1/2 with common denominator D=2. -/
def F : List (Part Nat) := [⟨[1,2],1⟩, ⟨[1,4],1⟩, ⟨[2,4],1⟩]

theorem normalized : ∀ x ∈ U, total out (bsc x) = 1000 := by decide
theorem covered : Covers U F 2 := by unfold Covers; decide
example : ¬ Covers U F 3 := by unfold Covers; decide

def exchange (a b x : Nat) := if x = a then b else if x = b then a else x
def permBits (a b c y : Nat) := exchange a b (exchange (a+c) (b+c) y)

theorem transitiveTwo {a b c : Nat} (hab : a ≠ b)
    (hy : (out.map (permBits a b c)).Perm out)
    (he : ∀ x ∈ [a,b], ∀ y ∈ out,
      bsc (exchange a b x) (permBits a b c y) = bsc x y) :
    Symmetric bsc out [a,b] := by
  intro x hx z hz
  have hg : ([a,b].map (exchange a b)).Perm [a,b] := by
    simp only [List.map, exchange, if_pos, if_neg hab.symm]
    exact List.Perm.swap _ _ _
  by_cases e : x = z
  · exact ⟨id,id,e,by simp,by simp,fun _ _ _ _ => rfl⟩
  · refine ⟨exchange a b,permBits a b c,?_,hg,hy,he⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hz
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp_all [exchange]

theorem valid : Valid bsc out U F := by
  intro O ho
  simp only [F,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact ⟨by decide,transitiveTwo (a:=1) (b:=2) (c:=4) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide,transitiveTwo (a:=1) (b:=4) (c:=2) (by decide) (by decide) (by decide)⟩
  · exact ⟨by decide,transitiveTwo (a:=2) (b:=4) (c:=1) (by decide) (by decide) (by decide)⟩

theorem union_success : ml bsc out U = 2520 := by decide
theorem pair_success : ∀ O ∈ F, ml bsc out O.words = 1800 := by decide
theorem weighted_sum :
    total F (fun O => O.weight * ml bsc out O.words) = 5400 := by decide

/-- The example in the note, 0.84 ≤ 0.9. Derived by invoking the actual
cover theorem, with the normalization 2 * 3 * 1000. -/
example : 2 * 2520 ≤ 5400 := by
  have h := fractional_cover (by decide : U.Nodup) covered valid 0
  simpa only [Nat.mul_zero, Nat.sub_zero, union_success, weighted_sum] using h

/-- At threshold 0.9 and cutoff 2, the small mass vanishes. -/
example : 2 * (ml bsc out U - U.length * 900) ≤ 0 := by
  have h := cutoff_sharp (by decide : U.Nodup) covered valid
    (B:=1000) (L:=2) (s:=900) (by decide) (by decide)
  simpa only [show smallMass F 2 = 0 by decide,Nat.zero_mul] using h

/- A cover with no transitivity hypothesis can fail the desired inequality.
Inputs 0 and 1 are indistinguishable and occur in both subcodes. -/

def Wbad (x y : Nat) := if x-1 = y then 3 else 0
def Ubad : List Nat := [0,1,2,3]
def Ybad : List Nat := [0,1,2]
def Fbad : List (Part Nat) := [⟨[0,1,2],1⟩, ⟨[0,1,3],1⟩]

theorem bad_data : Ubad.Nodup ∧ (∀ x ∈ Ubad, total Ybad (Wbad x) = 3) ∧
    (∀ O ∈ Fbad, O.words.Sublist Ubad) ∧ Covers Ubad Fbad 1 := by
  unfold Covers
  decide

/-- At s/B = 2/3 each part has zero excess, but the union succeeds with
probability 3/4. The fractional-cover inequality fails. -/
theorem bad_cover :
    total Fbad (fun O => O.weight * (ml Wbad Ybad O.words - O.words.length * 2)) <
      1 * (ml Wbad Ybad Ubad - Ubad.length * 2) := by decide

theorem bad_not_valid : ¬ Valid Wbad Ybad Ubad Fbad := by
  intro h
  exact Nat.not_lt_of_le (fractional_cover bad_data.1 bad_data.2.2.2 h 2) bad_cover

/-- If the gap term is scaled by a/b, clear the denominator b here. -/
def charged (a b : Nat) (L : List Nat) :=
  b * (scale Ubad.length * (ml Wbad Ybad L - L.length * 2)) +
  a * gap L (rho Wbad Ybad (scale Ubad.length) L) (scale Ubad.length * 2)

theorem corrected_tight :
    charge Wbad Ybad (scale Ubad.length) 2 Ubad =
    total Fbad (fun O => O.weight * charge Wbad Ybad (scale Ubad.length) 2 O.words) := by
  decide

/-- Sharpness of the common gap coefficient. For every 0 ≤ a/b < 1,
the same valid fractional cover violates the proposed weakened formula.
This statement keeps the gap on both sides. -/
theorem coefficient_sharp (a b : Nat) (hab : a < b) :
    total Fbad (fun O => O.weight * charged a b O.words) < charged a b Ubad := by
  have values : scale Ubad.length * (ml Wbad Ybad Ubad - Ubad.length * 2) = 24 ∧
      gap Ubad (rho Wbad Ybad (scale Ubad.length) Ubad) (scale Ubad.length * 2) = 24 ∧
      (∀ O ∈ Fbad, scale Ubad.length * (ml Wbad Ybad O.words - O.words.length * 2) = 0 ∧
        gap O.words (rho Wbad Ybad (scale Ubad.length) O.words) (scale Ubad.length * 2) = 24 ∧
        O.weight = 1) := by decide
  have h : total Fbad (fun O => O.weight * charged a b O.words) =
      total Fbad (fun _ => a * 24) := by
    apply total_congr
    intro O ho
    obtain ⟨h1,h2,h3⟩ := values.2.2 O ho
    rw [charged,h1,h2,h3,Nat.mul_zero,Nat.zero_add,Nat.one_mul]
  rw [h,total_const,charged,values.1,values.2.1,show Fbad.length = 2 by rfl]
  omega

end Overlap.Examples
