-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinBigImage.Defs
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Tactic.Ring

/-! # Adjoint traces from the spectrum and the matrix action -/

public section

namespace SpinBigImage

/-- Formula (9.2), including invariance under simultaneous scaling and duality. -/
theorem sec9_3_adjoint_trace_formula_proof {K : Type*} [Field K] {j : ℕ} (x : Fin j → K)
    (hx : ∀ i, x i ≠ 0) :
    adjTrace x = (∑ i, ∑ k, x i / x k) - 1 ∧
    adjTrace x = ((j : K) - 1) + ∑ i, ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), x i / x k ∧
    (∀ c : K, c ≠ 0 → adjTrace (fun i => c * x i) = adjTrace x) ∧
    adjTrace (fun i => (x i)⁻¹) = adjTrace x := by
  have he (y : Fin j → K) : adjTrace y = (∑ i, ∑ k, y i / y k) - 1 := by
    rw [adjTrace, Finset.sum_mul]
    simp only [Finset.mul_sum, div_eq_mul_inv]
  refine ⟨he x, ?_, ?_, ?_⟩
  · have hdiag (i : Fin j) : (∑ k, x i / x k) =
        (∑ k ∈ Finset.univ.filter (fun k => k ≠ i), x i / x k) + 1 := by
      rw [Finset.filter_ne']
      simpa only [div_self (hx i)] using
        (Finset.sum_erase_add Finset.univ (fun k => x i / x k) (Finset.mem_univ i)).symm
    rw [he]
    simp_rw [hdiag]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  · intro c hc
    simp only [he, mul_div_mul_left _ _ hc]
  · simp only [adjTrace, inv_inv]
    rw [mul_comm]

/-- The action on the trace quotient is the identity. Splitting off a
matrix unit of trace one works also when the dimension vanishes in K. -/
theorem sec9_3_adjoint_trace_matrix_proof {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (g : (Matrix (Fin n) (Fin n) K)ˣ) :
    LinearMap.trace K _ (conjMap g) =
      Matrix.trace (g : Matrix (Fin n) (Fin n) K) * Matrix.trace (↑g⁻¹ : Matrix (Fin n) (Fin n) K) ∧
    LinearMap.trace K _ (adjointMap g) =
      Matrix.trace (g : Matrix (Fin n) (Fin n) K) * Matrix.trace (↑g⁻¹ : Matrix (Fin n) (Fin n) K) - 1 := by
  let M := Matrix (Fin n) (Fin n) K
  have full : LinearMap.trace K _ (conjMap g) =
      Matrix.trace (g : Matrix (Fin n) (Fin n) K) * Matrix.trace (↑g⁻¹ : Matrix (Fin n) (Fin n) K) := by
    let entry := Matrix.entryLinearMap K K (m := Fin n) (n := Fin n)
    have hsum : conjMap g = ∑ i, ∑ j,
        (entry i j).smulRight (conjMap g (Matrix.single i j 1)) := by
      apply LinearMap.ext
      intro A
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, ← map_smul, ← map_sum]
      congr 1
      change A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : K)
      simpa [Matrix.smul_single] using (Matrix.matrix_eq_sum_single A)
    rw [hsum]
    simp only [map_sum, LinearMap.trace_smulRight, Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ((g : Matrix (Fin n) (Fin n) K) * Matrix.single i j (1 : K) * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  refine ⟨full, ?_⟩
  let t := Matrix.traceLinearMap (Fin n) K K
  let i : Fin n := ⟨0, hn⟩
  let E := Matrix.single i i (1 : K)
  have ht : t E = 1 := by simp [t, E]
  let A := conjMap g - t.smulRight E
  have ha (x : M) : A x ∈ traceless K n := by
    change t (conjMap g x - t x • E) = 0
    rw [map_sub, map_smul, ht, smul_eq_mul, mul_one]
    exact sub_eq_zero.mpr (Matrix.trace_units_conj g x)
  let F := A.codRestrict (traceless K n) ha
  have hcomp : F.comp (traceless K n).subtype = adjointMap g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change conjMap g x - t x • E = conjMap g x
    rw [show t x = 0 from x.property, zero_smul, sub_zero]
  rw [← hcomp, LinearMap.trace_comp_comm']
  change LinearMap.trace K _ (conjMap g - t.smulRight E) = _
  rw [map_sub, full, LinearMap.trace_smulRight, ht]

end SpinBigImage
