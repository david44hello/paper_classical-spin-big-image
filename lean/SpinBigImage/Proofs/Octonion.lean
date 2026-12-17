-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinBigImage.Defs
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Ring

/-!
# The trace-zero multiplication and its norm

The cross-product identities are all that is needed to check multiplicativity
over the coefficient ring. The trace formula uses the trace of a rank-one map.
-/

public section

namespace SpinBigImage

/-- Section 10.5. The scalar and vector parts give a unital multiplication
with multiplicative norm, using orthogonality and the cross-product identity. -/
theorem sec10_5_octonion_norm_proof {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : V →ₗ[R] V →ₗ[R] R) (X : V →ₗ[R] V →ₗ[R] V)
    (hsymm : ∀ x y, b x y = b y x)
    (hX₁ : ∀ x y, b (X x y) x = 0) (hX₂ : ∀ x y, b (X x y) y = 0)
    (hXX : ∀ x y, b (X x y) (X x y) = b x x * b y y - b x y ^ 2) :
    (∀ p : R × V, zornMul b X (1, 0) p = p ∧ zornMul b X p (1, 0) = p) ∧
    ∀ p q : R × V, zornNorm b (zornMul b X p q) = zornNorm b p * zornNorm b q := by
  constructor
  · rintro ⟨a, x⟩
    simp [zornMul]
  · rintro ⟨a, x⟩ ⟨c, y⟩
    simp only [zornNorm, zornMul, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hsymm y (X x y), hsymm x (X x y), hsymm y x, hX₁, hX₂, hXX]
    ring

/-- Section 10.5. Trace of the square of left cross multiplication on the seven. -/
theorem sec10_5_trace_normalization_proof {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (hdim : Module.finrank R V = 7)
    (b : V →ₗ[R] V →ₗ[R] R) (X : V →ₗ[R] V →ₗ[R] V) (x : V)
    (hsq : ∀ y, X x (X x y) = b x y • x - b x x • y) :
    LinearMap.trace R V ((X x).comp (X x)) = -6 * b x x := by
  have heq : (X x).comp (X x) = (b x).smulRight x - b x x • LinearMap.id := by
    ext y
    exact hsq y
  rw [heq, map_sub, LinearMap.trace_smulRight, map_smul, LinearMap.trace_id,
    hdim, smul_eq_mul, Nat.cast_ofNat]
  ring

end SpinBigImage
