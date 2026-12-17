-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinBigImage.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Finite and algebraic tests for sextic spectra -/

public section

namespace SpinBigImage

/-- The two alternatives for proper block dimensions in Proposition 6.2. -/
theorem prop_6_2_subset_sums_proof :
    properSubsetSums [6] = ∅ ∧ properSubsetSums [3, 3] = {3} ∧
    properSubsetSums [4, 2] = {2, 4} ∧ properSubsetSums [2, 2, 2] = {2, 4} ∧
    properSubsetSums [3, 3] ∩ properSubsetSums [4, 2] = ∅ ∧
    properSubsetSums [3, 3] ∩ properSubsetSums [2, 2, 2] = ∅ := by
  decide +kernel

/-- The fifth and sixth elementary symmetric functions for the three
reciprocal pairs, after trace normalization. -/
theorem prop_6_2_pairing_product_proof {K : Type*} [Field K] (x : Fin 3 → K) (b : K)
    (hx : ∀ i, x i ≠ 0) (hT : x 0 + x 1 + x 2 + b / x 0 + b / x 1 + b / x 2 ≠ 0) :
    let T := x 0 + x 1 + x 2 + b / x 0 + b / x 1 + b / x 2
    let roots : Multiset K := {x 0, x 1, x 2, b / x 0, b / x 1, b / x 2}
    Multiset.esymm roots 5 / T ^ 5 = (b / T ^ 2) ^ 2 ∧
      Multiset.esymm roots 6 / T ^ 6 = (b / T ^ 2) ^ 3 := by
  intro T roots
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have ht : T ≠ 0 := hT
  have h5 : Multiset.esymm roots 5 = b ^ 2 * T := by
    change Multiset.esymm
      (x 0 ::ₘ x 1 ::ₘ x 2 ::ₘ (b / x 0) ::ₘ (b / x 1) ::ₘ (b / x 2) ::ₘ 0) 5 = _
    simp [Multiset.esymm, Multiset.powersetCard_one, T]
    field_simp
    ring
  have h6 : Multiset.esymm roots 6 = b ^ 3 := by
    change Multiset.esymm
      (x 0 ::ₘ x 1 ::ₘ x 2 ::ₘ (b / x 0) ::ₘ (b / x 1) ::ₘ (b / x 2) ::ₘ 0) 6 = _
    simp [Multiset.esymm, Multiset.powersetCard_one]
    field_simp
  rw [h5, h6]
  constructor <;> field_simp

/-- Both smaller spectra tested in Proposition 6.2 contain a progression. -/
theorem prop_6_2_progression_proof {K : Type*} [Field K] :
    (∀ c q : K, Function.Injective (fun k : Fin 6 => c * q ^ (k : ℕ)) →
      ∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (c * q ^ (i : ℕ)) ^ 2 = (c * q ^ (j : ℕ)) * (c * q ^ (k : ℕ))) ∧
    (∀ a b z : K, Function.Injective ![a, a * z, a / z, b, b * z, b / z] →
      ∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (![a, a * z, a / z, b, b * z, b / z] i) ^ 2 =
          ![a, a * z, a / z, b, b * z, b / z] j * ![a, a * z, a / z, b, b * z, b / z] k) := by
  constructor
  · intro c q _
    refine ⟨1, 0, 2, by decide, by decide, by decide, ?_⟩
    change (c * q ^ 1) ^ 2 = (c * q ^ 0) * (c * q ^ 2)
    ring
  · intro a b z hi
    have hz : z ≠ 0 := by
      intro he
      apply (show (1 : Fin 6) ≠ 2 by decide)
      apply hi
      change a * z = a / z
      simp [he]
    refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
    change a ^ 2 = (a * z) * (a / z)
    field_simp

end SpinBigImage
