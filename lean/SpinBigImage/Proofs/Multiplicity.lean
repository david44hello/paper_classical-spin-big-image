-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinBigImage.Defs

/-! # Multiplicities of exponent differences for two six-dimensional representations -/

public section

namespace SpinBigImage

set_option maxHeartbeats 1000000 in
/-- The symmetric square and tensor product ratio tables in Section 9.3. -/
theorem sec9_3_multiplicity_tables_proof :
    ((sym2Expo ×ˢ sym2Expo).filter (fun p => p.1 ≠ p.2)).card = 30 ∧
    (∀ i j : Fin 3, i ≠ j → ratioMult sym2Expo (Pi.single i 1 - Pi.single j 1) = 3) ∧
    ((sym2Expo ×ˢ sym2Expo).filter (fun p => p.1 ≠ p.2 ∧
        ∀ i j : Fin 3, p.1 - p.2 ≠ Pi.single i 1 - Pi.single j 1)).card = 12 ∧
    (∀ p ∈ sym2Expo ×ˢ sym2Expo, p.1 ≠ p.2 →
        (∀ i j : Fin 3, p.1 - p.2 ≠ Pi.single i 1 - Pi.single j 1) →
        ratioMult sym2Expo (p.1 - p.2) = 1) ∧
    (∀ p ∈ sym2Expo ×ˢ sym2Expo, ∑ i, (p.1 - p.2) i = 0) ∧
    ((tensorExpo ×ˢ tensorExpo).filter (fun p => p.1 ≠ p.2)).card = 30 ∧
    (∀ i j : Fin 2, i ≠ j → ratioMult tensorExpo (Pi.single i 1 - Pi.single j 1, 0) = 3) ∧
    (∀ i j : Fin 3, i ≠ j → ratioMult tensorExpo (0, Pi.single i 1 - Pi.single j 1) = 2) ∧
    (∀ p ∈ tensorExpo ×ˢ tensorExpo, p.1 ≠ p.2 → (p.1 - p.2).1 ≠ 0 → (p.1 - p.2).2 ≠ 0 →
        ratioMult tensorExpo (p.1 - p.2) = 1) ∧
    ((tensorExpo ×ˢ tensorExpo).filter
        (fun p => p.1 ≠ p.2 ∧ (p.1 - p.2).1 ≠ 0 ∧ (p.1 - p.2).2 ≠ 0)).card = 12 := by
  decide +kernel

end SpinBigImage
