-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinBigImage.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-!
# Polynomial control of a matrix and its powers

The nilpotent part vanishes at the dimension by Cayley–Hamilton. To normalize
the characteristic polynomial we substitute the trace times the variable in
the characteristic matrix before taking its determinant.
-/

public section

namespace SpinBigImage

/-- Section 1.3. In dimension below the characteristic, a nonidentity
matrix of prime-power order has order equal to the characteristic. -/
theorem sec1_3_unipotent_order_proof {K : Type*} [Field K] {ℓ n k : ℕ} [Fact ℓ.Prime] [CharP K ℓ]
    (hn : n < ℓ) (g : Matrix (Fin n) (Fin n) K) (hg : g ^ (ℓ ^ k) = 1) :
    IsNilpotent (g - 1) ∧ g ^ ℓ = 1 ∧ (g ≠ 1 → orderOf g = ℓ) := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl he =>
    have h : g = 1 := Subsingleton.elim _ _
    exact ⟨⟨1, Subsingleton.elim _ _⟩, Subsingleton.elim _ _, fun h' => (h' h).elim⟩
  | inr he =>
    have hnil : IsNilpotent (g - 1) := by
      refine ⟨ℓ ^ k, ?_⟩
      rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right g), hg, one_pow, sub_self]
    have hc := sub_eq_zero.mp
      (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
    have hnzero := Matrix.aeval_self_charpoly (g - 1)
    rw [hc, Fintype.card_fin, map_pow, Polynomial.aeval_X] at hnzero
    have hzero : (g - 1) ^ ℓ = 0 := pow_eq_zero_of_le hn.le hnzero
    rw [sub_pow_char_of_commute _ (Commute.one_right g), one_pow, sub_eq_zero] at hzero
    exact ⟨hnil, hzero, orderOf_eq_prime hzero⟩

open Polynomial

/-- Section 2.1. Normalization by the trace removes a common scalar. -/
theorem sec2_1_normalized_scaling_proof {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (c : K) (hc : c ≠ 0) (hT : M.trace ≠ 0) :
    normalizedCharpoly (c • M) = normalizedCharpoly M := by
  let f (t : K) := compRingHom (C t * X)
  have hmatrix : (c • M).charmatrix.map (f (c * M.trace)) =
      C c • M.charmatrix.map (f M.trace) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.map_apply, Matrix.charmatrix_apply_eq, f, map_sub, coe_compRingHom_apply,
        X_comp, C_comp, Matrix.smul_apply, smul_eq_mul, map_mul]
      ring
    · simp only [Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ hij, f, map_neg,
        coe_compRingHom_apply, C_comp, Matrix.smul_apply, smul_eq_mul, map_mul, mul_neg]
  have hpoly : f (c * M.trace) (c • M).charpoly = C c ^ n * f M.trace M.charpoly := by
    rw [Matrix.charpoly, Matrix.charpoly, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, hmatrix,
      Matrix.det_smul, Fintype.card_fin]
  unfold normalizedCharpoly
  rw [Matrix.trace_smul, smul_eq_mul]
  change C ((c * M.trace) ^ n)⁻¹ * f (c * M.trace) (c • M).charpoly =
    C (M.trace ^ n)⁻¹ * f M.trace M.charpoly
  have hscale : ((c * M.trace) ^ n)⁻¹ * c ^ n = (M.trace ^ n)⁻¹ := by
    apply mul_right_cancel₀ (pow_ne_zero n hT)
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero n (mul_ne_zero hc hT)),
      inv_mul_cancel₀ (pow_ne_zero n hT)]
  rw [hpoly, ← mul_assoc, ← map_pow, ← map_mul, hscale]

end SpinBigImage
