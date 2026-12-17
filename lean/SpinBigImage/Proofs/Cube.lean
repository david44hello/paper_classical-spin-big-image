-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinBigImage.Defs
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Detecting cube edges by multiplicity

At a nonzero coordinate of a difference there is only one possible ordered
pair of signs. At a zero coordinate the two signs agree, with two choices.
-/

public section

namespace SpinBigImage

private theorem signs_unique (a b c e : Bool)
    (h : (if a then (1:ℚ)/2 else -1/2) - (if b then 1/2 else -1/2) =
      (if c then 1/2 else -1/2) - (if e then 1/2 else -1/2))
    (hz : (if a then (1:ℚ)/2 else -1/2) - (if b then 1/2 else -1/2) = 0 → a = c) :
    a = c ∧ b = e := by
  cases a <;> cases b <;> cases c <;> cases e <;> norm_num at *

/-- Section 14.2. The ordered pairs realizing a given cube difference are
in bijection with Boolean assignments on its zero coordinates. -/
theorem cubeDiffMult_proof {r : ℕ} (d : Fin r → ℚ)
    (hd : ∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) :
    cubeDiffMult d = 2 ^ (r - diffSupport d) := by
  let Z := {i : Fin r // d i = 0}
  have hZ : Fintype.card Z = r - diffSupport d := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => d i = 0)
    rw [Finset.card_univ, Fintype.card_fin] at h
    unfold Z diffSupport
    rw [Fintype.card_subtype]
    exact Nat.eq_sub_of_add_eq h
  have hw : Fintype.card (Z → Bool) = 2 ^ (r - diffSupport d) := by
    rw [Fintype.card_fun, Fintype.card_bool, hZ]
  rw [← hw, ← Finset.card_univ]
  unfold cubeDiffMult
  refine Finset.card_bij (fun p _ => fun i : Z => p.1 i.val)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro p hp q hq he
    have ep := (Finset.mem_filter.mp hp).2
    have eq := (Finset.mem_filter.mp hq).2
    have hboth (i : Fin r) : p.1 i = q.1 i ∧ p.2 i = q.2 i := by
      apply signs_unique
      · exact congrFun (ep.trans eq.symm) i
      · intro hzero
        exact congrFun he ⟨i, (congrFun ep i).symm.trans hzero⟩
    exact Prod.ext (funext fun i => (hboth i).1) (funext fun i => (hboth i).2)
  · intro w _
    let u (i : Fin r) := if h : d i = 0 then w ⟨i, h⟩ else decide (d i = 1)
    let v (i : Fin r) := if h : d i = 0 then w ⟨i, h⟩ else decide (d i = -1)
    refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change spinWeight u - spinWeight v = d
      funext i
      by_cases hi : d i = 0
      · simp [spinWeight, u, v, hi]
      · rcases hd i with hh | hh | hh
        · norm_num [spinWeight, u, v, dite_eq_right hi, hh]
        · exact (hi hh).elim
        · norm_num [spinWeight, u, v, dite_eq_right hi, hh]
    · funext i
      change u i.val = w i
      exact dite_eq_left i.property

/-- Among nonzero differences the edge multiplicity singles out exactly
the differences supported on one coordinate. -/
theorem cubeEdge_proof {r : ℕ} (hr : 1 ≤ r) (d : Fin r → ℚ)
    (hd : ∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) :
    cubeDiffMult d = 2 ^ (r - 1) ↔ diffSupport d = 1 := by
  have hle : diffSupport d ≤ r := by
    unfold diffSupport
    simpa using Finset.card_filter_le Finset.univ (fun i => d i ≠ 0)
  rw [cubeDiffMult_proof d hd, Nat.pow_right_inj (by decide : 1 < 2)]
  omega

/-- Section 14.2. All ternary differences occur, and the numerical
multiplicity of each nonzero difference recovers the oriented edges. -/
theorem sec14_2_cube_differences_proof (r : ℕ) :
    (∀ d : Fin r → ℚ, (∃ w w' : Fin r → Bool, spinWeight w - spinWeight w' = d) ↔
      ∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) ∧
    (∀ d : Fin r → ℚ, (∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) →
      cubeDiffMult d = 2 ^ (r - diffSupport d)) ∧
    (((Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).image
      (fun p => spinWeight p.1 - spinWeight p.2)).filter (· ≠ 0)).card = 3 ^ r - 1 ∧
    (∑ j ∈ Finset.Icc 1 r, r.choose j * 2 ^ j * 2 ^ (r - j) = 2 ^ r * (2 ^ r - 1)) ∧
    (∀ d : Fin r → ℚ, (∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) → d ≠ 0 →
      (cubeDiffMult d = 2 ^ (r - 1) ↔ diffSupport d = 1)) := by
  have realized (d : Fin r → ℚ) :
      (∃ w w' : Fin r → Bool, spinWeight w - spinWeight w' = d) ↔
        ∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1 := by
    constructor
    · rintro ⟨u, v, rfl⟩ i
      cases hu : u i <;> cases hv : v i <;> norm_num [spinWeight, hu, hv]
    · intro hd
      have hpos : 0 < cubeDiffMult d := by
        rw [cubeDiffMult_proof d hd]
        exact Nat.pow_pos (by decide)
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact ⟨p.1, p.2, (Finset.mem_filter.mp hp).2⟩
  refine ⟨realized, cubeDiffMult_proof, ?_, ?_, ?_⟩
  · let T := ({-1, 0, 1} : Finset ℚ)
    have hT : T.card = 3 := by decide
    have hset : (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).image
        (fun p => spinWeight p.1 - spinWeight p.2) =
        Fintype.piFinset (fun _ : Fin r => T) := by
      ext d
      simpa [Fintype.mem_piFinset, T] using realized d
    have hz : 0 ∈ Fintype.piFinset (fun _ : Fin r => T) := by
      simp [Fintype.mem_piFinset, T]
    rw [hset, Finset.filter_ne', Finset.card_erase_of_mem hz, Fintype.card_piFinset_const, hT]
  · have hIcc : Finset.Icc 1 r = (Finset.range (r+1)).erase 0 := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
      omega
    have hsum : (∑ j ∈ Finset.Icc 1 r, r.choose j) = 2 ^ r - 1 := by
      have h := Finset.sum_erase_add (Finset.range (r+1)) (fun j => r.choose j)
        (show 0 ∈ Finset.range (r+1) by simp)
      rw [Nat.sum_range_choose, Nat.choose_zero_right, ← hIcc] at h
      omega
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hj).2, mul_comm]
  · intro d hd hne
    have hr : 1 ≤ r := by
      by_contra! h
      have : r = 0 := by omega
      subst r
      exact hne (Subsingleton.elim _ _)
    exact cubeEdge_proof hr d hd

end SpinBigImage
