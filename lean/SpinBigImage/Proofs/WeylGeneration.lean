-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinBigImage.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Generation of the symmetric and signed permutation groups (Section 14.2)

* `sec14_2_unsigned_generation_proof`: an `r`-cycle and an `(r-1)`-cycle make a permutation
  group of `Fin r` doubly transitive; conjugating a transposition then yields every
  transposition, and transpositions generate the full symmetric group.
* `sec14_2_sign_generation_proof`: conjugating one axis reversal by elements with prescribed
  unsigned part gives every axis reversal; any signed permutation is an element of the group with
  the same unsigned part times a product of axis reversals.
-/

@[expose] public section

namespace SpinBigImage
open Matrix

/-! ### Unsigned generation -/

/-- Every point is moved by a cycle whose support has full cardinality. -/
theorem weyl_full_cycle_moves {r : ℕ} (σ : Equiv.Perm (Fin r)) (hc : σ.support.card = r)
    (x : Fin r) : σ x ≠ x := by
  have huniv : σ.support = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hc)
  rw [← Equiv.Perm.mem_support, huniv]
  exact Finset.mem_univ x

/-- A permutation of `Fin r` with support of size `r - 1` (and at least two moved points)
fixes exactly one point `p` and moves every other point. -/
theorem weyl_unique_fixed {r : ℕ} (σ : Equiv.Perm (Fin r)) (hcyc : σ.IsCycle)
    (hc : σ.support.card = r - 1) :
    ∃ p : Fin r, σ p = p ∧ ∀ x, x ≠ p → σ x ≠ x := by
  classical
  have h2 := hcyc.two_le_card_support
  obtain ⟨p, hp⟩ : ∃ p, p ∉ σ.support := by
    by_contra hall
    push Not at hall
    have huniv : σ.support = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hr : σ.support.card = r := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨p, Equiv.Perm.notMem_support.mp hp, ?_⟩
  have hsub : σ.support ⊆ Finset.univ.erase p := fun y hy =>
    Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hy), Finset.mem_univ y⟩
  have hcard : (Finset.univ.erase p).card ≤ σ.support.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin, hc]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro x hx
  rw [← Equiv.Perm.mem_support, heq]
  exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩

/-- Double transitivity from an `r`-cycle and an `(r-1)`-cycle. -/
theorem weyl_two_transitive {r : ℕ} (H : Subgroup (Equiv.Perm (Fin r)))
    (σ₁ σ₂ : Equiv.Perm (Fin r)) (h₁ : σ₁ ∈ H) (h₂ : σ₂ ∈ H)
    (hσ₁ : σ₁.IsCycle) (hσ₁c : σ₁.support.card = r)
    (hσ₂ : σ₂.IsCycle) (hσ₂c : σ₂.support.card = r - 1) :
    ∀ x y a b : Fin r, x ≠ y → a ≠ b → ∃ h ∈ H, h x = a ∧ h y = b := by
  classical
  obtain ⟨p, hp, hmove⟩ := weyl_unique_fixed σ₂ hσ₂ hσ₂c
  obtain ⟨q, hq⟩ := hσ₂.nonempty_support
  have hqp : q ≠ p := fun h => (Equiv.Perm.mem_support.mp hq) (h ▸ hp)
  -- every ordered pair of distinct points can be sent to `(p, q)`
  have key : ∀ x y : Fin r, x ≠ y → ∃ h ∈ H, h x = p ∧ h y = q := by
    intro x y hxy
    obtain ⟨k, hk⟩ := hσ₁.exists_pow_eq (weyl_full_cycle_moves σ₁ hσ₁c x)
      (weyl_full_cycle_moves σ₁ hσ₁c p)
    have hy : (σ₁ ^ k) y ≠ p := by
      rw [← hk]
      exact fun h => hxy ((σ₁ ^ k).injective h).symm
    obtain ⟨m, hm⟩ := hσ₂.exists_pow_eq (hmove _ hy) (hmove q hqp)
    refine ⟨σ₂ ^ m * σ₁ ^ k, H.mul_mem (H.pow_mem h₂ m) (H.pow_mem h₁ k), ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, hk]
      exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hp m
    · rw [Equiv.Perm.mul_apply, hm]
  intro x y a b hxy hab
  obtain ⟨g₁, hg₁, hg₁x, hg₁y⟩ := key x y hxy
  obtain ⟨g₂, hg₂, hg₂a, hg₂b⟩ := key a b hab
  refine ⟨g₂⁻¹ * g₁, H.mul_mem (H.inv_mem hg₂) hg₁, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hg₁x, ← hg₂a]
    exact Equiv.Perm.inv_eq_iff_eq.mpr rfl
  · rw [Equiv.Perm.mul_apply, hg₁y, ← hg₂b]
    exact Equiv.Perm.inv_eq_iff_eq.mpr rfl

theorem sec14_2_unsigned_generation_proof {r : ℕ} (H : Subgroup (Equiv.Perm (Fin r)))
    (σ₁ σ₂ τ : Equiv.Perm (Fin r)) (h₁ : σ₁ ∈ H) (h₂ : σ₂ ∈ H) (hτ : τ ∈ H)
    (hσ₁ : σ₁.IsCycle) (hσ₁c : σ₁.support.card = r)
    (hσ₂ : σ₂.IsCycle) (hσ₂c : σ₂.support.card = r - 1)
    (hτs : τ.IsSwap) : H = ⊤ := by
  classical
  have htrans := weyl_two_transitive H σ₁ σ₂ h₁ h₂ hσ₁ hσ₁c hσ₂ hσ₂c
  obtain ⟨x, y, hxy, rfl⟩ := hτs
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨a, b, hab, rfl⟩
  obtain ⟨h, hh, hx, hy⟩ := htrans x y a b hxy hab
  rw [← hx, ← hy, Equiv.swap_apply_apply]
  exact H.mul_mem (H.mul_mem hh hτ) (H.inv_mem hh)

/-! ### Sign generation -/

/-- Signed permutations are closed under composition. -/
theorem weyl_signed_mul {r : ℕ} {a b : Equiv.Perm (Fin r × Bool)} (ha : IsSignedPerm a)
    (hb : IsSignedPerm b) : IsSignedPerm (a * b) := by
  intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb x, ha (b x)]

/-- Conjugating an axis reversal by a signed permutation with unsigned part `π` gives the
reversal of the axis `π i`. -/
theorem weyl_conj_axisFlip {r : ℕ} (g : Equiv.Perm (Fin r × Bool)) (hg : IsSignedPerm g)
    (π : Equiv.Perm (Fin r)) (hπ : ∀ x, (g x).1 = π x.1) (i : Fin r) :
    g * axisFlip i * g⁻¹ = axisFlip (π i) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext1 x
  obtain ⟨a, s⟩ := x
  simp only [Equiv.Perm.mul_apply, axisFlip, Equiv.coe_fn_mk]
  by_cases ha : a = i
  · subst ha
    have h1 : (g (a, s)).1 = π a := hπ (a, s)
    rw [ite_eq_left rfl, ite_eq_left h1]
    exact hg (a, s)
  · have h1 : (g (a, s)).1 ≠ π i := by
      rw [hπ (a, s)]
      exact fun h => ha (π.injective h)
    rw [ite_eq_right ha, ite_eq_right h1]

/-- Every axis reversal lies in `G`. -/
theorem weyl_all_flips {r : ℕ} (G : Subgroup (Equiv.Perm (Fin r × Bool)))
    (hW : ∀ g ∈ G, IsSignedPerm g)
    (hunsigned : ∀ π : Equiv.Perm (Fin r), ∃ g ∈ G, ∀ x, (g x).1 = π x.1)
    (i : Fin r) (hflip : axisFlip i ∈ G) (j : Fin r) : axisFlip j ∈ G := by
  classical
  obtain ⟨g, hg, hπ⟩ := hunsigned (Equiv.swap i j)
  have hconj := weyl_conj_axisFlip g (hW g hg) (Equiv.swap i j) hπ i
  rw [Equiv.swap_apply_left] at hconj
  rw [← hconj]
  exact G.mul_mem (G.mul_mem hg hflip) (G.inv_mem hg)

/-- A signed permutation that preserves every axis and fixes `(a, true)` for every `a` outside
a finite set `S` lies in `G` (induction on `S`, peeling off one axis reversal at a time). -/
theorem weyl_diag_mem {r : ℕ} (G : Subgroup (Equiv.Perm (Fin r × Bool)))
    (hW : ∀ g ∈ G, IsSignedPerm g) (hflips : ∀ j : Fin r, axisFlip j ∈ G)
    (S : Finset (Fin r)) :
    ∀ k : Equiv.Perm (Fin r × Bool), IsSignedPerm k → (∀ x, (k x).1 = x.1) →
      (∀ a, a ∉ S → k (a, true) = (a, true)) → k ∈ G := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k hk _ hfix
    have hk1 : k = 1 := by
      ext1 x
      obtain ⟨a, s⟩ := x
      have ht := hfix a (Finset.notMem_empty a)
      cases s with
      | true => exact ht
      | false =>
        have := hk (a, true)
        simp only [ht] at this
        exact this
    rw [hk1]
    exact G.one_mem
  | insert a S haS ih =>
    intro k hk hdiag hfix
    by_cases hka : k (a, true) = (a, true)
    · refine ih k hk hdiag fun b hb => ?_
      by_cases hba : b = a
      · rw [hba]; exact hka
      · exact hfix b (by simp [hba, hb])
    · have hflipa := hflips a
      have hk' : IsSignedPerm (k * axisFlip a) := weyl_signed_mul hk (hW _ hflipa)
      have hdiag' : ∀ x, ((k * axisFlip a) x).1 = x.1 := by
        intro x
        obtain ⟨b, s⟩ := x
        rw [Equiv.Perm.mul_apply, hdiag]
        simp only [axisFlip, Equiv.coe_fn_mk]
        split_ifs <;> rfl
      have hfix' : ∀ b, b ∉ S → (k * axisFlip a) (b, true) = (b, true) := by
        intro b hb
        rw [Equiv.Perm.mul_apply]
        by_cases hba : b = a
        · subst hba
          simp only [axisFlip, Equiv.coe_fn_mk]
          have hsgn := hk (b, true)
          have h1 : (k (b, true)).1 = b := hdiag (b, true)
          have h2 : (k (b, true)).2 = false := by
            cases h : (k (b, true)).2 with
            | false => rfl
            | true => exact absurd (Prod.ext h1 h) hka
          simp only [h1, h2] at hsgn
          exact hsgn
        · simp only [axisFlip, Equiv.coe_fn_mk, ite_eq_right hba]
          exact hfix b (by simp [hba, hb])
      have hmem := ih (k * axisFlip a) hk' hdiag' hfix'
      have hinv : axisFlip a * axisFlip a = 1 := by
        ext1 x
        obtain ⟨b, s⟩ := x
        simp only [Equiv.Perm.mul_apply, axisFlip, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
        by_cases hba : b = a <;> simp [hba]
      have : k = k * axisFlip a * axisFlip a := by rw [mul_assoc, hinv, mul_one]
      rw [this]
      exact G.mul_mem hmem hflipa

/-- The unsigned part of a signed permutation is injective on axes. -/
theorem weyl_unsigned_injective {r : ℕ} (h : Equiv.Perm (Fin r × Bool)) (hh : IsSignedPerm h) :
    Function.Injective (fun a : Fin r => (h (a, true)).1) := by
  intro a b hab
  simp only at hab
  by_contra hne
  by_cases hs : (h (a, true)).2 = (h (b, true)).2
  · exact hne (congrArg Prod.fst (h.injective (Prod.ext hab hs)))
  · have hb := hh (b, true)
    have heq : h (b, false) = h (a, true) := by
      simp only [Bool.not_true] at hb
      rw [hb]
      refine Prod.ext hab.symm ?_
      simp only
      cases h1 : (h (a, true)).2 <;> cases h2 : (h (b, true)).2 <;> simp_all
    have := h.injective heq
    simp at this

/-- The first coordinate of `h x` depends only on the axis of `x`. -/
theorem weyl_unsigned_fst {r : ℕ} (h : Equiv.Perm (Fin r × Bool)) (hh : IsSignedPerm h)
    (x : Fin r × Bool) : (h x).1 = (h (x.1, true)).1 := by
  obtain ⟨a, s⟩ := x
  cases s with
  | true => rfl
  | false =>
    have := hh (a, true)
    simp only [Bool.not_true] at this
    rw [this]

theorem sec14_2_sign_generation_proof {r : ℕ} (G : Subgroup (Equiv.Perm (Fin r × Bool)))
    (hW : ∀ g ∈ G, IsSignedPerm g)
    (hunsigned : ∀ π : Equiv.Perm (Fin r), ∃ g ∈ G, ∀ x, (g x).1 = π x.1)
    (i : Fin r) (hflip : axisFlip i ∈ G) :
    ∀ g : Equiv.Perm (Fin r × Bool), IsSignedPerm g → g ∈ G := by
  classical
  intro h hh
  have hflips := weyl_all_flips G hW hunsigned i hflip
  have hinj := weyl_unsigned_injective h hh
  let π : Equiv.Perm (Fin r) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  obtain ⟨g, hg, hgπ⟩ := hunsigned π
  have hk : IsSignedPerm (g⁻¹ * h) := weyl_signed_mul (hW _ (G.inv_mem hg)) hh
  have hdiag : ∀ x, ((g⁻¹ * h) x).1 = x.1 := by
    intro x
    rw [Equiv.Perm.mul_apply]
    set z := g⁻¹ (h x) with hz
    have hgz : g z = h x := (Equiv.Perm.inv_eq_iff_eq.mp hz.symm).symm
    have e1 : (g z).1 = (h (z.1, true)).1 := hgπ z
    have e2 : (h x).1 = (h (x.1, true)).1 := weyl_unsigned_fst h hh x
    rw [hgz, e2] at e1
    exact (hinj e1).symm
  have hmem := weyl_diag_mem G hW hflips Finset.univ (g⁻¹ * h) hk hdiag
    (fun a ha => absurd (Finset.mem_univ a) ha)
  have : h = g * (g⁻¹ * h) := by rw [mul_inv_cancel_left]
  rw [this]
  exact G.mul_mem hg hmem

end SpinBigImage
