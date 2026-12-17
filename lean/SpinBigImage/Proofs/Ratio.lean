-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinBigImage.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.Interval.Finset.Nat

/-!
# A lower and an upper bound for the ratio set

Represent nonzero squares modulo the prime by squaring integers between one
and `(ℓ - 1) / 2`. Opposite representatives cannot both occur.
-/

public section

namespace SpinBigImage

/-- Section 4.6. The root subgroup and its square multipliers force many
different ratios, although there are at most as many as ordered pairs. -/
theorem sec4_6_ratio_bound_proof {K : Type*} [Field K] [DecidableEq K] {m ℓ : ℕ} [Fact ℓ.Prime]
    (lam : Fin m → K) (ζ : K) (hζ : orderOf ζ = ℓ) (hmem : ζ ∈ ratioSet lam)
    (hsq : ∀ a : ℕ, ¬ ℓ ∣ a → ∀ ρ ∈ ratioSet lam, ρ ^ (a ^ 2) ∈ ratioSet lam) :
    (ℓ - 1) / 2 ≤ (ratioSet lam).card ∧ (ratioSet lam).card ≤ m * (m - 1) := by
  constructor
  · have hp : ℓ.Prime := Fact.out
    have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨ℓ, hp.pos, hζ ▸ pow_orderOf_eq_one ζ⟩
    let S := Finset.Icc 1 ((ℓ - 1) / 2)
    have hc : S.card = (ℓ - 1) / 2 := by simp [S]
    rw [← hc]
    apply Finset.card_le_card_of_injOn (fun a => ζ ^ (a ^ 2))
    · intro a ha
      obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
      exact hsq a (Nat.not_dvd_of_pos_of_lt ha₁ (by omega)) ζ hmem
    · intro a ha b hb he
      obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hb
      have hmod := hfin.pow_eq_pow_iff_modEq.mp he
      rw [hζ, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow] at hmod
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hmod with h | h
      · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : a < ℓ),
          Nat.mod_eq_of_lt (by omega : b < ℓ)] at h
        exact h
      · have hsum : ℓ ∣ a + b := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, h, neg_add_cancel]
        exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < a + b) (by omega : a + b < ℓ) hsum).elim
  · unfold ratioSet
    refine Finset.card_image_le.trans ((Finset.card_le_card
      (t := (Finset.univ : Finset (Fin m)).offDiag) ?_).trans ?_)
    · intro p hp
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        (Finset.mem_filter.mp hp).2.1⟩
    · rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub, mul_one]

end SpinBigImage
