-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.GroupTheory.Solvable
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Irreducibility on normal subgroups with solvable quotient

Descend the derived series. If an irreducible normal subgroup N becomes
reducible on its commutator, there is a nonzero trace-zero endomorphism
commuting with that commutator. Conjugation by N acts on the space of these
endomorphisms through an abelian group. Its simultaneous eigenlines cannot
move under generators of order larger than the dimension of the space.
-/

public section

namespace SpinBigImage

open Module
namespace Restriction

variable {k P V : Type*} [Field k] [Group P] [AddCommGroup V] [Module k V]

private def Stable (ρ : Representation k P V) (N : Subgroup P) (W : Submodule k V) : Prop :=
  ∀ g ∈ N, ∀ x ∈ W, ρ g x ∈ W

private def SimpleOn (ρ : Representation k P V) (N : Subgroup P) : Prop :=
  ∀ W : Submodule k V, Stable ρ N W → W ≠ ⊥ → W = ⊤

variable [FiniteDimensional k V]

/-- A minimal simultaneous invariant subspace of commuting operators consists
of common eigenvectors. -/
private theorem commonEigen [IsAlgClosed k] [Nontrivial V] {ι : Type*}
    (F : ι → End k V) (hc : ∀ i j, Commute (F i) (F j)) :
    ∃ v : V, v ≠ 0 ∧ ∃ χ : ι → k, ∀ i, F i v = χ i • v := by
  let good (W : Submodule k V) := W ≠ ⊥ ∧ ∀ i, ∀ x ∈ W, F i x ∈ W
  obtain ⟨W, hw, hmin⟩ := exists_minimal_of_wellFoundedLT good
    ⟨⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top⟩
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw.1
  obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.mp hw.1
  refine ⟨v, hv0, ?_⟩
  suffices ∀ i, ∃ a : k, F i v = a • v by exact Classical.axiomOfChoice this
  intro i
  obtain ⟨a, ha⟩ := End.exists_eigenvalue ((F i).restrict (hw.2 i) : End k W)
  obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
  have hx' : (x : V) ∈ (F i).eigenspace a :=
    End.mem_eigenspace_iff.mpr (congrArg Subtype.val hx.apply_eq_smul)
  have hgood : good (W ⊓ (F i).eigenspace a) := by
    refine ⟨(Submodule.ne_bot_iff _).mpr ⟨x, ⟨x.property, hx'⟩, fun he => hx.2 (Subtype.ext he)⟩, ?_⟩
    intro j y hy
    refine ⟨hw.2 j y hy.1, End.mem_eigenspace_iff.mpr ?_⟩
    rw [← End.mul_apply, (hc i j).eq, End.mul_apply, End.mem_eigenspace_iff.mp hy.2, map_smul]
  exact ⟨a, End.mem_eigenspace_iff.mp (hmin hgood inf_le_left hv).2⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]

omit [FiniteDimensional k V] in
/-- A line preserved by a generator of order ℓ is fixed pointwise. -/
private theorem fixLine (R : Representation k P V) (g : P) (hg : g ^ ℓ = 1)
    (v : V) (hv : v ≠ 0) (a : k) (ha : R g v = a • v) : R g v = v := by
  have he : End.HasEigenvector (R g) a v := ⟨End.mem_eigenspace_iff.mpr ha, hv⟩
  have hh := he.pow_apply ℓ
  rw [← map_pow, hg, map_one, End.one_apply] at hh
  have hpow : a ^ ℓ = 1 := smul_left_injective k hv (hh.symm.trans (one_smul k v).symm)
  have hone : a = 1 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := ℓ)
    rw [sub_pow_char, hpow, one_pow, sub_self]
  rw [ha, hone, one_smul]

omit [FiniteDimensional k V] in
/-- If two distinct translates along a prime cycle span the same line,
the generator fixes the vector. -/
private theorem fixCycle (R : Representation k P V) {g : P} (hg : orderOf g = ℓ)
    (v : V) (hv : v ≠ 0) {a b : Fin ℓ} (hab : a < b)
    (hu : ∃ c : k, R (g ^ b.val) v = c • R (g ^ a.val) v) : R g v = v := by
  obtain ⟨c, hc⟩ := hu
  let d := b.val - a.val
  have hd : d.Coprime (orderOf g) := by
    rw [hg, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)]
    exact Nat.not_dvd_of_pos_of_lt (by unfold d; omega) (by unfold d; omega)
  have he : R (g ^ d) v = c • v := by
    apply (R.apply_bijective (g ^ a.val)).injective
    rwa [← End.mul_apply, ← map_mul, ← pow_add, Nat.add_sub_of_le (show a.val ≤ b.val from hab.le),
      map_smul]
  have hf := fixLine R (g ^ d) (by rw [pow_right_comm, ← hg, pow_orderOf_eq_one, one_pow]) v hv c he
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hd
  have hfix (n : ℕ) : R ((g ^ d) ^ n) v = v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, map_mul, End.mul_apply, hf, ih]
  exact hm ▸ hfix m

/-- An abelian action on the indicated normal subgroup has simultaneous
eigenvectors. If each eigenspace is a line, the dimension bound makes each
generator fix such a vector. -/
private theorem fixedVector [IsAlgClosed k] [Nontrivial V] (R : Representation k P V)
    (hgen : Subgroup.closure {g : P | orderOf g = ℓ} = ⊤) (hd : finrank k V < ℓ)
    (N : Subgroup P) [hN : N.Normal] (hc : ∀ x y : N, Commute (R x) (R y))
    (hline : ∀ (χ : N → k) (x y : V), x ≠ 0 → (∀ n : N, R n x = χ n • x) →
      (∀ n : N, R n y = χ n • y) → ∃ c : k, y = c • x) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : P, R g v = v := by
  let F (i : N) : End k V := R i
  obtain ⟨v, hv, χ, hχ⟩ := commonEigen F hc
  refine ⟨v, hv, fun g => ?_⟩
  have hg : g ∈ Subgroup.closure {g : P | orderOf g = ℓ} := hgen.symm ▸ Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, End.mul_apply, hy, hx]
  | inv x _ hx => exact R.inv_apply_eq_iff.mpr hx.symm
  | mem g hg =>
    change orderOf g = ℓ at hg
    let w (a : Fin ℓ) := R (g ^ a.val) v
    let φ (a : Fin ℓ) (n : N) := χ ⟨(g ^ a.val)⁻¹ * n * g ^ a.val,
      hN.conj_mem' n n.property _⟩
    have hw (a : Fin ℓ) : w a ≠ 0 :=
      fun he => hv ((R.apply_bijective _).injective (he.trans (map_zero _).symm))
    have hφ (a : Fin ℓ) (n : N) : R n (w a) = φ a n • w a := by
      let z : N := ⟨(g ^ a.val)⁻¹ * n * g ^ a.val, hN.conj_mem' n n.property _⟩
      change R n (R (g ^ a.val) v) = χ z • R (g ^ a.val) v
      rw [← map_smul, ← hχ, show F z = R z from rfl, ← End.mul_apply, ← End.mul_apply,
        ← map_mul, ← map_mul, show g ^ a.val * (z : P) = n * g ^ a.val by
          dsimp [z]; group]
    have hni : ¬Function.Injective φ := by
      intro hi
      have hInd := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo F
        (fun i j => End.mapsTo_maxGenEigenspace_of_comm (hc j i))
      have hmem (a : Fin ℓ) : w a ∈ ⨅ n, (F n).maxGenEigenspace (φ a n) := by
        apply (End.mem_iInf_maxGenEigenspace_iff F _ _).mpr
        intro n
        refine ⟨1, ?_⟩
        rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, sub_eq_zero]
        exact hφ a n
      have hli : LinearIndependent k w := (hInd.comp hi).linearIndependent _ hmem hw
      exact hd.not_ge (by simpa using hli.fintype_card_le_finrank)
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨a, b, he, hne⟩ := hni
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact fixCycle R hg v hv hab (hline (φ a) (w a) (w b) (hw a) (hφ a) (he.symm ▸ hφ b))
    · exact fixCycle R hg v hv hba (hline (φ b) (w b) (w a) (hw b) (hφ b) (he ▸ hφ a))

/-- If a normal subgroup acts reducibly, irreducibility upstairs supplies
complementary nonzero invariant spaces downstairs. Take a minimal submodule
and translate it outside a maximal proper one. -/
private theorem splitStable (ρ : Representation k P V) {N L : Subgroup P}
    (hN : SimpleOn ρ N) [hL : L.Normal] (hred : ¬SimpleOn ρ L) :
    ∃ U W : Submodule k V, Stable ρ L U ∧ Stable ρ L W ∧ U ≠ ⊥ ∧ W ≠ ⊥ ∧ IsCompl U W := by
  unfold SimpleOn at hred
  push Not at hred
  obtain ⟨B, hB, hB0, hBtop⟩ := hred
  obtain ⟨W, hBW, ⟨hw, hwtop⟩, hmax⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun W => Stable ρ L W ∧ W ≠ ⊤) B ⟨hB, hBtop⟩
  obtain ⟨A, ⟨ha, ha0⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun A => Stable ρ L A ∧ A ≠ ⊥) ⟨B, hB, hB0⟩
  have hmove : ∃ g : N, ¬ A.map (ρ g) ≤ W := by
    by_contra! hn
    let D := ⨅ g : N, W.comap (ρ g)
    have hD : Stable ρ N D := by
      intro y hy v hv
      apply (Submodule.mem_iInf _).mpr
      intro g
      have h := ((Submodule.mem_iInf _).mp hv) (g * ⟨y, hy⟩)
      change ρ g (ρ y v) ∈ W
      change ρ ((g : P) * y) v ∈ W at h
      rwa [map_mul, End.mul_apply] at h
    have had : A ≤ D := le_iInf fun g => Submodule.map_le_iff_le_comap.mp (hn g)
    have ht := hN D hD (ne_bot_of_le_ne_bot ha0 had)
    apply hwtop
    apply top_unique
    have h := iInf_le (fun g : N => W.comap (ρ g)) (1 : N)
    change D ≤ W.comap (ρ 1) at h
    simpa [ht, End.one_eq_id] using h
  obtain ⟨g, hg⟩ := hmove
  let U := A.map (ρ g)
  have hu : Stable ρ L U := by
    rintro y hy _ ⟨x, hx, rfl⟩
    refine ⟨ρ ((g : P)⁻¹ * y * g) x, ha _ (hL.conj_mem' _ hy g) x hx, ?_⟩
    rw [← End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, End.mul_apply]
  have hi : U ⊓ W = ⊥ := by
    let I := A ⊓ W.comap (ρ g)
    have hI : Stable ρ L I := by
      intro y hy x hx
      refine ⟨ha y hy x hx.1, ?_⟩
      have h := hw _ (hL.conj_mem _ hy g) _ hx.2
      change ρ g (ρ y x) ∈ W
      rw [map_mul, End.mul_apply, ρ.inv_self_apply, map_mul, End.mul_apply] at h
      exact h
    have he : I = ⊥ := by
      by_contra h
      exact hg (Submodule.map_le_iff_le_comap.mpr
        ((hmin (y := I) ⟨hI, h⟩ inf_le_left).trans inf_le_right))
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x, hx, rfl⟩, hxw⟩
    have hx0 : x ∈ I := ⟨hx, hxw⟩
    rw [he, Submodule.mem_bot] at hx0
    simp [hx0]
  have hs : U ⊔ W = ⊤ := by
    by_contra h
    have hstable : Stable ρ L (U ⊔ W) := by
      intro y hy x hx
      obtain ⟨u, hux, w, hwx, rfl⟩ := Submodule.mem_sup.mp hx
      exact Submodule.mem_sup.mpr ⟨_, hu y hy u hux, _, hw y hy w hwx, (map_add _ _ _).symm⟩
    exact hg (le_sup_left.trans (hmax ⟨hstable, h⟩ le_sup_right))
  exact ⟨U, W, hu, hw, fun h => hg (show U ≤ W from h ▸ bot_le),
    ne_bot_of_le_ne_bot hB0 hBW, disjoint_iff.mpr hi, codisjoint_iff.mpr hs⟩

/-- Every nonzero simultaneous eigenoperator for conjugation by an irreducible
subgroup is invertible, since its kernel is invariant. -/
private theorem eigenBijective (ρ : Representation k P V) {N : Subgroup P}
    (hN : SimpleOn ρ N) (χ : N → k) (A : End k V) (ha : A ≠ 0)
    (he : ∀ n : N, (ρ.linHom ρ) n A = χ n • A) : Function.Bijective A := by
  have hs : Stable ρ N A.ker := by
    intro n hn x hx
    let y : N := ⟨n, hn⟩
    have h := LinearMap.congr_fun (he y⁻¹) x
    change ρ n⁻¹ (A (ρ (n⁻¹)⁻¹ x)) = χ y⁻¹ • A x at h
    rw [inv_inv, LinearMap.mem_ker.mp hx, smul_zero] at h
    exact LinearMap.mem_ker.mpr (ρ.inv_apply_eq_iff.mp h |>.trans (map_zero _))
  have hi : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    exact by_contra fun h => ha (LinearMap.ker_eq_top.mp (hN _ hs h))
  exact ⟨hi, (LinearMap.injective_iff_surjective).mp hi⟩

private theorem eigenLine [IsAlgClosed k] [Nontrivial V] (ρ : Representation k P V)
    {N : Subgroup P} (hN : SimpleOn ρ N) (χ : N → k) (A B : End k V) (ha : A ≠ 0)
    (he : ∀ n : N, (ρ.linHom ρ) n A = χ n • A)
    (hf : ∀ n : N, (ρ.linHom ρ) n B = χ n • B) : ∃ c : k, B = c • A := by
  let e := LinearEquiv.ofBijective A (eigenBijective ρ hN χ A ha he)
  obtain ⟨c, hc⟩ := End.exists_eigenvalue (e.symm.toLinearMap.comp B)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have h : B v = c • A v := by
    have h' : e.symm (B v) = c • v := hv.apply_eq_smul
    exact (e.symm_apply_eq.mp h').trans (map_smul e c v)
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra hn
  have hi := (eigenBijective ρ hN χ _ hn (by
    intro n
    rw [map_sub, map_smul, hf, he, smul_sub, smul_comm c])).injective
  exact hv.2 (hi (by rw [LinearMap.sub_apply, LinearMap.smul_apply, h, sub_self, map_zero]))

/-- The traceless part of the commutant is a subrepresentation under conjugation
by the whole group, by normality. -/
private def tracelessFixed (ρ : Representation k P V) (L : Subgroup P) [hL : L.Normal] :
    Subrepresentation (ρ.linHom ρ) where
  toSubmodule := {
    carrier := {A | LinearMap.trace k V A = 0 ∧ ∀ n ∈ L, (ρ.linHom ρ) n A = A}
    zero_mem' := ⟨map_zero _, fun _ _ => map_zero _⟩
    add_mem' := by
      intro a b ha hb
      exact ⟨by rw [map_add, ha.1, hb.1, zero_add], fun n hn => by
        rw [map_add, ha.2 n hn, hb.2 n hn]⟩
    smul_mem' := by
      intro c a ha
      exact ⟨by rw [map_smul, ha.1, smul_zero], fun n hn => by rw [map_smul, ha.2 n hn]⟩ }
  apply_mem_toSubmodule := by
    intro g A hA
    constructor
    · change LinearMap.trace k V (ρ g * (A * ρ g⁻¹)) = 0
      rw [← mul_assoc, LinearMap.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
      exact hA.1
    · intro n hn
      have h := hA.2 _ (hL.conj_mem' _ hn g)
      rw [map_mul, map_mul, End.mul_apply, End.mul_apply] at h
      exact (ρ.linHom ρ).inv_apply_eq_iff.mp h

/-- A proper invariant direct summand gives a nonscalar projection. Subtract
its scalar trace part to construct a nonzero traceless operator. -/
private theorem hasTraceless (ρ : Representation k P V) {N L : Subgroup P}
    (hN : SimpleOn ρ N) [L.Normal] (hred : ¬SimpleOn ρ L)
    (hd : (finrank k V : k) ≠ 0) : Nontrivial (tracelessFixed ρ L).toSubmodule := by
  obtain ⟨U, W, hu, hw, hu0, hw0, hc⟩ := splitStable ρ hN hred
  let A := U.projection W hc
  have hA (n : P) (hn : n ∈ L) : (ρ.linHom ρ) n A = A := by
    apply LinearMap.ext
    intro x
    change ρ n (A (ρ n⁻¹ x)) = A x
    obtain ⟨u, hux, w, hwx, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ U ⊔ W from hc.sup_eq_top.symm ▸ Submodule.mem_top)
    have hp : ∀ y ∈ U, A y = y := fun _ hy => Submodule.projection_apply_of_mem_left hc hy
    have hq : ∀ y ∈ W, A y = 0 := fun _ hy => Submodule.projection_apply_of_mem_right hc hy
    rw [map_add, map_add, hp _ (hu _ (L.inv_mem hn) _ hux), hq _ (hw _ (L.inv_mem hn) _ hwx),
      add_zero, ρ.self_inv_apply, map_add, hp _ hux, hq _ hwx, add_zero]
  let t := LinearMap.trace k V A
  let d : k := finrank k V
  let B := d • A - t • (LinearMap.id : End k V)
  have hB : B ∈ (tracelessFixed ρ L).toSubmodule := by
    constructor
    · unfold B
      rw [map_sub, map_smul, map_smul, LinearMap.trace_id, smul_eq_mul, smul_eq_mul]
      exact sub_eq_zero.mpr (mul_comm d t)
    · intro n hn
      have hi : (ρ.linHom ρ) n LinearMap.id = LinearMap.id := by
        ext x
        exact ρ.self_inv_apply n x
      unfold B
      rw [map_sub, map_smul, map_smul, hA n hn, hi]
  refine Submodule.nontrivial_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr ⟨B, hB, ?_⟩)
  intro he
  have h := sub_eq_zero.mp he
  obtain ⟨w, hw', hwne⟩ := W.ne_bot_iff.mp hw0
  obtain ⟨u, hu', hune⟩ := U.ne_bot_iff.mp hu0
  have h1 := LinearMap.congr_fun h w
  have h2 := LinearMap.congr_fun h u
  simp only [A, LinearMap.smul_apply, LinearMap.id_apply, Submodule.projection_apply_of_mem_right hc hw',
    smul_zero] at h1
  have ht : t = 0 := (smul_eq_zero.mp h1.symm).resolve_right hwne
  simp only [A, LinearMap.smul_apply, Submodule.projection_apply_of_mem_left hc hu',
    ht, zero_smul] at h2
  exact hd ((smul_eq_zero.mp h2).resolve_right hune)

open scoped commutatorElement in
/-- Descend one abelian layer of the derived series. -/
private theorem descend [Nontrivial V] [IsAlgClosed k] (ρ : Representation k P V)
    (hgen : Subgroup.closure {g : P | orderOf g = ℓ} = ⊤) (hd : finrank k V ^ 2 < ℓ)
    (N : Subgroup P) [N.Normal] (hN : SimpleOn ρ N) : SimpleOn ρ ⁅N, N⁆ := by
  have hd' : (finrank k V : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k ℓ]
    have hp := Module.finrank_pos (R := k) (M := V)
    exact Nat.not_dvd_of_pos_of_lt hp (by nlinarith)
  by_contra hred
  let E := tracelessFixed ρ ⁅N, N⁆
  let R := E.toRepresentation
  have : Nontrivial E.toSubmodule := hasTraceless ρ hN hred hd'
  have hdim : finrank k E.toSubmodule < ℓ := by
    refine E.toSubmodule.finrank_le.trans_lt ?_
    change finrank k (V →ₗ[k] V) < ℓ
    rw [Module.finrank_linearMap]
    simpa only [sq] using hd
  have hc (x y : N) : Commute (R x) (R y) := by
    have he : R ⁅(x : P), (y : P)⁆ = 1 := by
      apply LinearMap.ext
      intro A
      exact Subtype.ext (A.property.2 _ (Subgroup.commutator_mem_commutator x.property y.property))
    have hxy : (x : P) * y = ⁅(x : P), (y : P)⁆ * (y * (x : P)) := by
      rw [commutatorElement_def]
      group
    change R x * R y = R y * R x
    rw [← map_mul, hxy, map_mul, he, one_mul, map_mul]
  have hline (χ : N → k) (x y : E.toSubmodule) (hx : x ≠ 0)
      (ex : ∀ n : N, R n x = χ n • x) (ey : ∀ n : N, R n y = χ n • y) :
      ∃ c : k, y = c • x := by
    obtain ⟨c, hc⟩ := eigenLine ρ hN χ x.val y.val (fun h => hx (Subtype.ext h))
      (fun n => congrArg Subtype.val (ex n)) (fun n => congrArg Subtype.val (ey n))
    exact ⟨c, Subtype.ext hc⟩
  obtain ⟨A, hA, hfix⟩ := fixedVector R hgen hdim N hc hline
  have hi (n : N) : (ρ.linHom ρ) n LinearMap.id = (1 : k) • LinearMap.id := by
    rw [one_smul]
    ext v
    exact ρ.self_inv_apply n v
  obtain ⟨c, he⟩ := eigenLine ρ hN (fun _ => 1) LinearMap.id A.val
    (show (1 : End k V) ≠ 0 from one_ne_zero) hi (fun n => by
      rw [one_smul]
      exact congrArg Subtype.val (hfix n))
  have ht : LinearMap.trace k V A.val = 0 := A.property.1
  rw [he, map_smul, LinearMap.trace_id, smul_eq_mul] at ht
  exact hA (Subtype.ext (he.trans (by rw [(mul_eq_zero.mp ht).resolve_right hd', zero_smul]; rfl)))

end Restriction

open Restriction

/-- Lemma 1.1. A subgroup with solvable quotient contains a term of the
derived series. All terms act irreducibly by the abelian-layer argument. -/
theorem lemma_1_1_proof {k : Type*} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    {P : Type*} [Group P] [Finite P] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k P V)
    (hgen : Subgroup.closure {g : P | orderOf g = ℓ} = ⊤)
    (hirr : ρ.IsIrreducible) (hℓ : Module.finrank k V ^ 2 < ℓ)
    (J : Subgroup P) [J.Normal] (hsolv : Group.IsSolvable (P ⧸ J)) :
    Representation.IsIrreducible (ρ.comp J.subtype) := by
  have hρ : IsSimpleOrder (Subrepresentation ρ) := hirr
  have hne : (⊥ : Submodule k V) ≠ ⊤ := by
    intro h
    exact (bot_ne_top (α := Subrepresentation ρ)) (Subrepresentation.toSubmodule_injective h)
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp
    (fun _ => hne (Subsingleton.elim _ _))
  have hs (m : ℕ) : SimpleOn ρ (derivedSeries P m) := by
    induction m with
    | zero =>
      intro W hw hW
      let B : Subrepresentation ρ := ⟨W, fun g _ hx => hw g (Subgroup.mem_top _) _ hx⟩
      rcases IsSimpleOrder.eq_bot_or_eq_top B with h | h
      · exact (hW (congrArg Subrepresentation.toSubmodule h)).elim
      · exact congrArg Subrepresentation.toSubmodule h
    | succ m ih => exact descend ρ hgen hℓ _ ih
  obtain ⟨m, hm⟩ := hsolv.solvable
  have hle : derivedSeries P m ≤ J := by
    have h := map_derivedSeries_le_derivedSeries (QuotientGroup.mk' J) m
    rwa [hm, Subgroup.map_le_iff_le_comap, MonoidHom.comap_bot, QuotientGroup.ker_mk'] at h
  have : Nontrivial (Subrepresentation (ρ.comp J.subtype)) :=
    ⟨⊥, ⊤, fun h => hne (congrArg Subrepresentation.toSubmodule h)⟩
  apply IsSimpleOrder.mk
  intro B
  by_cases hB : B.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hB)
  · right
    apply Subrepresentation.toSubmodule_injective
    exact hs m B.toSubmodule (fun g hg _ hx => B.apply_mem_toSubmodule ⟨g, hle hg⟩ hx) hB

end SpinBigImage
