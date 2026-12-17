-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.Sort

/-!
# Definitions for the Lean companion of "Galois Symmetries Break the Single-Prime Barrier"

Only the finite and algebraic objects used by the formalized statements are defined here.
-/

@[expose] public section

namespace SpinBigImage

/-- Section 4.6: the finite set of ratios `lam i / lam j` of two different eigenvalues, over ordered
pairs of positions `i ≠ j` with `lam i ≠ lam j`. -/
def ratioSet {K : Type*} [Field K] [DecidableEq K] {m : ℕ} (lam : Fin m → K) : Finset K :=
  ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ lam p.1 ≠ lam p.2)).image
    (fun p => lam p.1 / lam p.2)

/-- Section 14.1: the spin weight `½(±e₁ ± ⋯ ± e_r)` labelled by a sign vector
(`true` is the sign `+`). -/
def spinWeight {r : ℕ} (w : Fin r → Bool) : Fin r → ℚ :=
  fun i => if w i then 1 / 2 else -1 / 2

/-- Section 14.2: the number of ordered pairs of cube vertices whose weight difference is `d`. -/
def cubeDiffMult {r : ℕ} (d : Fin r → ℚ) : ℕ :=
  ((Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).filter
    (fun p => spinWeight p.1 - spinWeight p.2 = d)).card

/-- Section 14.2: the number of nonzero coordinates of a weight difference. -/
def diffSupport {r : ℕ} (d : Fin r → ℚ) : ℕ :=
  (Finset.univ.filter (fun i => d i ≠ 0)).card

/-- Section 14.2: signed permutations of the `r` axes, realized as permutations of
`Fin r × Bool` (axis, sign) that commute with reversing every sign. -/
def IsSignedPerm {r : ℕ} (g : Equiv.Perm (Fin r × Bool)) : Prop :=
  ∀ x : Fin r × Bool, g (x.1, !x.2) = ((g x).1, !(g x).2)

/-- Section 14.2: the signed permutation reversing the single axis `i` and fixing every
other axis with its sign. -/
def axisFlip {r : ℕ} (i : Fin r) : Equiv.Perm (Fin r × Bool) where
  toFun x := if x.1 = i then (x.1, !x.2) else x
  invFun x := if x.1 = i then (x.1, !x.2) else x
  left_inv x := by
    obtain ⟨a, s⟩ := x
    by_cases h : a = i <;> simp [h]
  right_inv x := by
    obtain ⟨a, s⟩ := x
    by_cases h : a = i <;> simp [h]

/-- Section 2.1, (2.1): the trace-normalized characteristic polynomial
`P*(X) = T^{-n} P(T X)` of an `n × n` matrix with trace `T`. -/
noncomputable def normalizedCharpoly {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) : Polynomial K :=
  Polynomial.C (M.trace ^ n)⁻¹ * (M.charpoly).comp (Polynomial.C M.trace * Polynomial.X)

/-- Section 10.5: the multiplication `(a, x)(c, y) = (ac - b(x, y), ay + cx + X(x, y))` on
`R × V` built from a bilinear form `b` and a cross product `X`. -/
def zornMul {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : V →ₗ[R] V →ₗ[R] R) (X : V →ₗ[R] V →ₗ[R] V) (p q : R × V) : R × V :=
  (p.1 * q.1 - b p.2 q.2, p.1 • q.2 + q.1 • p.2 + X p.2 q.2)

/-- Section 10.5: the norm `a² + b(x, x)` on `R × V`. -/
def zornNorm {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : V →ₗ[R] V →ₗ[R] R) (p : R × V) : R :=
  p.1 ^ 2 + b p.2 p.2

/-- Section 9.3, (9.2): `a(U) = (∑ x) (∑ x⁻¹) - 1` for a list of roots indexed by `Fin j`. -/
def adjTrace {K : Type*} [Field K] {j : ℕ} (x : Fin j → K) : K :=
  (∑ i, x i) * (∑ i, (x i)⁻¹) - 1

/-- Section 9.3: conjugation `A ↦ g A g⁻¹` on `n × n` matrices by an invertible matrix `g`. -/
def conjMap {K : Type*} [Field K] {n : ℕ} (g : (Matrix (Fin n) (Fin n) K)ˣ) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun A := (g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

/-- Section 9.3: the traceless `n × n` matrices. -/
def traceless (K : Type*) [Field K] (n : ℕ) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) K K)

/-- Section 9.3: the adjoint action of an invertible matrix on the traceless matrices. -/
def adjointMap {K : Type*} [Field K] {n : ℕ} (g : (Matrix (Fin n) (Fin n) K)ˣ) :
    traceless K n →ₗ[K] traceless K n :=
  (conjMap g).restrict (fun A hA => by
    simp only [traceless, LinearMap.mem_ker, Matrix.traceLinearMap_apply] at hA ⊢
    change Matrix.trace ((g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)) = 0
    rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul, hA])

/-- Section 9.3: positions of the symmetric square of a triple, `x_i x_j` with `i ≤ j`, as
exponent vectors `e_i + e_j`. -/
def sym2Expo : Finset (Fin 3 → ℤ) :=
  ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 ≤ p.2)).image
    (fun p => Pi.single p.1 1 + Pi.single p.2 1)

/-- Section 9.3: positions of the tensor product of a plane and a triple, `a_i x_j`, as exponent
vectors `(e_i, f_j)`. -/
def tensorExpo : Finset ((Fin 2 → ℤ) × (Fin 3 → ℤ)) :=
  (Finset.univ : Finset (Fin 2 × Fin 3)).image (fun p => (Pi.single p.1 1, Pi.single p.2 1))

/-- Section 9.3: multiplicity of the ratio exponent vector `v` among ordered pairs of distinct
positions of a finite set of exponent vectors. -/
def ratioMult {A : Type*} [AddCommGroup A] [DecidableEq A] (S : Finset A) (v : A) : ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ p.1 - p.2 = v)).card

/-- Proposition 6.2 (Section 6.6): sums of the proper nonempty sublists of a list of local factor
degrees. -/
def properSubsetSums (L : List ℕ) : Finset ℕ :=
  ((L.sublists.filter (fun s => s ≠ [] ∧ s.length < L.length)).map List.sum).toFinset

end SpinBigImage
