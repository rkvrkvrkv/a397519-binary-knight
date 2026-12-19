import Encode
import Asymptotic
import UPairs

/-!
The divisor factor in an explicit finite bound.
Here tau is the cardinality of an actual list of positive divisors, and
maxTau H is its maximum on the half-open interval [1,H). Both use the
value zero for an empty range.
-/
namespace DP.Gen

def divisors (x : Nat) : List Nat :=
  (List.range (x+1)).filter (fun p => decide (0 < p ∧ p ∣ x))

def tau (x : Nat) := (divisors x).length

def maxTau : Nat → Nat
  | 0 => 0
  | H+1 => max (maxTau H) (tau H)

theorem mem_divisors {x p : Nat} (hx : 0 < x) : p ∈ divisors x ↔ p ∣ x := by
  rw [divisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2.2, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hx h),
    Nat.pos_of_dvd_of_pos h hx, h⟩⟩

theorem divisors_nodup (x : Nat) : (divisors x).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem tau_le_maxTau {x H : Nat} (h : x < H) : tau x ≤ maxTau H := by
  induction H with
  | zero => omega
  | succ H ih =>
    rw [maxTau]
    by_cases e : x = H
    · rw [e]; exact Nat.le_max_right _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- Characterization as a least upper bound, including H=0 and H=1. -/
theorem maxTau_le {H t : Nat} :
    maxTau H ≤ t ↔ ∀ x, 0 < x → x < H → tau x ≤ t := by
  constructor
  · intro hm x _ h
    exact Nat.le_trans (tau_le_maxTau h) hm
  intro h
  induction H with
  | zero => exact Nat.zero_le _
  | succ H ih =>
    rw [maxTau, Nat.max_le]
    refine ⟨ih (fun x hx hl => h x hx (by omega)), ?_⟩
    by_cases hz : 0 < H
    · exact h H hz (by omega)
    rw [Nat.eq_zero_of_not_pos hz]
    exact Nat.zero_le _

/-- A positive integer x < H has an injection from its divisors
into the first maxTau H natural numbers. -/
theorem tau_codes {H x : Nat} (hx : 0 < x) (h : x < H) :
    Codes (fun p => p ∣ x) (maxTau H) := by
  refine codes_le ?_ (tau_le_maxTau h)
  refine coded_image (interval_codes (tau x)) (fun i => (divisors x)[i]?.getD 0) ?_
  intro p hp
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((mem_divisors hx).mpr hp)
  exact ⟨i,hi,by dsimp only; rw [List.getElem?_eq_getElem hi, he]; rfl⟩

theorem tau_le_code {x M : Nat} (hx : 0 < x) (hc : Codes (fun p => p ∣ x) M) :
    tau x ≤ M :=
  length_le_codes hc (divisors_nodup x) (fun _ h => (mem_divisors hx).mp h)

/-- Every fixed positive power of maxTau H is O(H). -/
theorem maxTau_bound (D : Nat) (hd : 0 < D) :
    ∃ C : Nat, ∀ H : Nat, (maxTau H)^D ≤ C*H := by
  obtain ⟨C,h⟩ := divisor_bound D
  refine ⟨C,?_⟩
  intro H
  induction H with
  | zero => simp [maxTau, Nat.zero_pow hd]
  | succ H ih =>
    rw [maxTau]
    rcases Nat.le_total (tau H) (maxTau H) with hl | hl
    · rw [Nat.max_eq_left hl]
      exact Nat.le_trans ih (Nat.mul_le_mul_left C (Nat.le_succ H))
    rw [Nat.max_eq_right hl]
    by_cases hH : 0 < H
    · obtain ⟨t,ht,htc⟩ := h H hH
      have hh := tau_le_code (M:=t) hH htc
      exact Nat.le_trans (Nat.pow_le_pow_left hh D)
        (Nat.le_trans ht (Nat.mul_le_mul_left C (Nat.le_succ H)))
    rw [Nat.eq_zero_of_not_pos hH, show tau 0 = 0 by rfl, Nat.zero_pow hd]
    exact Nat.zero_le _

end DP.Gen
