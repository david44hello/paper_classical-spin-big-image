-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The inertia exponent bound and the dimensions in the spin decomposition -/

public section

namespace SpinBigImage

/-- The strict upper bound contradicts the least size of an exponent
for a nontrivial character of order at most the dimension. -/
theorem lemma_1_2_inequality_proof (C : ℝ) {ℓ f n b : ℕ} (hℓ : 2 ≤ ℓ) (hf : 1 ≤ f) (hb : 1 ≤ b)
    (hbn : b ≤ n) (hC : (n : ℝ) * C < (ℓ : ℝ) - 1) :
    C * (((ℓ : ℝ) ^ f - 1) / ((ℓ : ℝ) - 1)) < ((ℓ : ℝ) ^ f - 1) / n ∧
    ((ℓ : ℝ) ^ f - 1) / n ≤ ((ℓ : ℝ) ^ f - 1) / b := by
  have hp : 1 < (ℓ : ℝ) := by exact_mod_cast (show 1 < ℓ by omega)
  have hx : 0 < (ℓ : ℝ) ^ f - 1 := sub_pos.mpr (one_lt_pow₀ hp (by omega))
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbn' : (b : ℝ) ≤ n := by exact_mod_cast hbn
  refine ⟨?_, div_le_div_of_nonneg_left hx.le hb' hbn'⟩
  rw [← mul_div_assoc, div_lt_div_iff₀ (sub_pos.mpr hp) (hb'.trans_le hbn')]
  simpa only [mul_left_comm, mul_comm, mul_assoc] using mul_lt_mul_of_pos_left hC hx

/-- In the lower half of row 2r+1 of Pascal's triangle the only subset
with sum r(2r+1) for r at least three is the singleton at position two. -/
theorem sec15_1_dimension_count_proof (r : ℕ) :
    (∑ i ∈ Finset.range (r + 1), (2 * r + 1).choose i = 2 ^ (2 * r)) ∧
    (2 * r + 1).choose 2 = r * (2 * r + 1) ∧
    3 * (2 * r + 1).choose 3 = (2 * r - 1) * (r * (2 * r + 1)) ∧
    (3 ≤ r → ∀ i, 3 ≤ i → i ≤ r → r * (2 * r + 1) < (2 * r + 1).choose i) ∧
    (3 ≤ r → 1 + (2 * r + 1) < r * (2 * r + 1)) ∧
    (3 ≤ r → ∀ S : Finset ℕ, S ⊆ Finset.range (r + 1) →
      (∑ i ∈ S, (2 * r + 1).choose i = r * (2 * r + 1) ↔ S = {2})) := by
  have h2 : (2 * r + 1).choose 2 = r * (2 * r + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [Nat.choose_succ_right_eq _ 1, Nat.choose_one_right, Nat.add_sub_cancel]
    ring
  have h3 : 3 * (2 * r + 1).choose 3 = (2 * r - 1) * (r * (2 * r + 1)) := by
    rw [mul_comm 3, Nat.choose_succ_right_eq _ 2, h2,
      show 2 * r + 1 - 2 = 2 * r - 1 by omega, mul_comm]
  have hlarge (hr : 3 ≤ r) (i : ℕ) (hi : 3 ≤ i) (hir : i ≤ r) :
      r * (2 * r + 1) < (2 * r + 1).choose i := by
    induction i, hi using Nat.le_induction with
    | base =>
      apply Nat.lt_of_mul_lt_mul_left (a := 3)
      rw [h3]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
    | succ i _ ih =>
      exact (ih (by omega)).trans_le (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hsmall (hr : 3 ≤ r) : 1 + (2 * r + 1) < r * (2 * r + 1) := by
    nlinarith
  refine ⟨?_, h2, h3, hlarge, hsmall, ?_⟩
  · rw [Nat.sum_range_choose_halfway, pow_mul, show 2 ^ 2 = (4:ℕ) by decide]
  intro hr S hs
  constructor
  · intro he
    have hi (i : ℕ) (his : i ∈ S) : i ≤ 2 := by
      have hb := Finset.single_le_sum (f := fun j => (2 * r + 1).choose j)
        (fun _ _ => Nat.zero_le _) his
      rw [he] at hb
      have hir := Finset.mem_range.mp (hs his)
      by_contra! h
      exact (hlarge hr i (by omega) (by omega)).not_ge hb
    have hmem : 2 ∈ S := by
      by_contra h
      have hsub : S ⊆ {0, 1} := by
        intro i his
        have := hi i his
        have hn : i ≠ 2 := fun e => h (e ▸ his)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hb := Finset.sum_le_sum_of_subset (f := fun j => (2 * r + 1).choose j) hsub
      rw [he] at hb
      exact (hsmall hr).not_ge (by simpa using hb)
    have hsum := Finset.sum_erase_add S (fun i => (2 * r + 1).choose i) hmem
    rw [h2, he] at hsum
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun i his => ?_⟩
    by_contra hne
    have hpos : 0 < (2 * r + 1).choose i := Nat.choose_pos (by have := hi i his; omega)
    have hb := Finset.single_le_sum (f := fun j => (2 * r + 1).choose j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, his⟩)
    omega
  · rintro rfl
    exact (Finset.sum_singleton _ _).trans h2

end SpinBigImage
