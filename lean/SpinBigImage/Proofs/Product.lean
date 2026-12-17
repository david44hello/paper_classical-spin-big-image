-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Solvable

/-!
# Independence of profinite factors and lifting across central kernels

For a finite set of coordinates we keep their joint kernel. If adding one more
coordinate destroyed surjectivity on another factor, a finite simple quotient
of the latter would factor through the new coordinate.
-/

public section

namespace SpinBigImage

/-- A proper closed normal subgroup of a profinite group lies in the kernel of
a continuous surjection to a finite simple group. -/
private theorem simpleQuotient {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    (N : Subgroup P) [N.Normal] (hc : IsClosed (N : Set P)) (hn : N ≠ ⊤) :
    ∃ M : Subgroup P, ∃ _ : M.Normal, N ≤ M ∧ IsOpen (M : Set P) ∧
      Finite (P ⧸ M) ∧ IsSimpleGroup (P ⧸ M) := by
  classical
  have hN : N = sInf {U : Subgroup P | IsOpen (U : Set P) ∧ N ≤ U} :=
    ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨N, hc⟩
  have hex : ∃ U : Subgroup P, IsOpen (U : Set P) ∧ N ≤ U ∧ U ≠ ⊤ := by
    by_contra! h
    exact hn (hN.trans (sInf_eq_top.mpr fun U hU => h U hU.1 hU.2))
  obtain ⟨U, hu, hle, hproper⟩ := hex
  have : Finite (P ⧸ U) := U.quotient_finite_of_isOpen hu
  have : U.FiniteIndex := U.finiteIndex_of_finite_quotient
  have ho : IsOpen (U.normalCore : Set P) :=
    U.normalCore.isOpen_of_isClosed_of_finiteIndex (U.normalCore_isClosed (U.isClosed_of_isOpen hu))
  let good (m : ℕ) := ∃ M : Subgroup P, M.Normal ∧ N ≤ M ∧ IsOpen (M : Set P) ∧
    M ≠ ⊤ ∧ M.index = m
  have existsIndex : ∃ m, good m :=
    ⟨_, U.normalCore, inferInstance, Subgroup.normal_le_normalCore.mpr hle, ho,
      fun he => hproper (top_unique (he ▸ U.normalCore_le)), rfl⟩
  obtain ⟨M, hM, hNM, hOpen, hne, hind⟩ := Nat.find_spec existsIndex
  have : Finite (P ⧸ M) := M.quotient_finite_of_isOpen hOpen
  have : M.FiniteIndex := M.finiteIndex_of_finite_quotient
  have : Nontrivial (P ⧸ M) := QuotientGroup.nontrivial_iff.mpr hne
  refine ⟨M, hM, hNM, hOpen, inferInstance, IsSimpleGroup.mk ?_⟩
  intro A hA
  let q := QuotientGroup.mk' M
  have hinj : Function.Injective (Subgroup.comap q) :=
    Subgroup.comap_injective (QuotientGroup.mk'_surjective M)
  have hsub : M ≤ A.comap q := QuotientGroup.le_comap_mk' M A
  rcases hsub.eq_or_lt with h | h
  · left
    apply hinj
    rw [MonoidHom.comap_bot, show q.ker = M from QuotientGroup.ker_mk' M]
    exact h.symm
  · right
    by_contra hneA
    have hproperA : A.comap q ≠ ⊤ := fun he => hneA (hinj (he.trans (Subgroup.comap_top q).symm))
    have hmin := Nat.find_min' existsIndex (m := (A.comap q).index)
      ⟨A.comap q, hA.comap q, hNM.trans h.le, Subgroup.isOpen_mono h.le hOpen, hproperA, rfl⟩
    exact (Subgroup.index_strictAnti h).not_ge (hind ▸ hmin)

/-- Descend a continuous quotient with discrete target along a compact surjection. -/
private theorem factorQuotient {G P Q : Type} [Group G] [Group P] [Group Q]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace P] [T2Space P]
    (f : G →* P) (g : G →* Q) (hc : Continuous f) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (ho : IsOpen (g.ker : Set G)) (hker : f.ker ≤ g.ker) :
    ∃ b : P →* Q, Function.Surjective b ∧ IsOpen (b.ker : Set P) := by
  let b := f.liftOfSurjective hf ⟨g, hker⟩
  have hbf (x : G) : b (f x) = g x :=
    f.liftOfRightInverse_comp_apply (Function.surjInv hf) (Function.rightInverse_surjInv hf)
      ⟨g, hker⟩ x
  refine ⟨b, fun y => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hg y
    exact ⟨f x, (hbf x).trans hx⟩
  · apply (hc.isClosedMap.isQuotientMap hc hf).isCoinducing.isOpen_preimage.mp
    have heq : f ⁻¹' (b.ker : Set P) = (g.ker : Set G) := by
      ext x
      change b (f x) = 1 ↔ g x = 1
      rw [hbf]
    rwa [heq]

/-- Section 4.6. Pairwise separation by finite simple quotients forces full
simultaneous surjectivity, even for infinitely many profinite targets. The open
kernel conditions express continuity to a discrete finite group. -/
theorem sec4_6_simultaneous_product_proof {G ι : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {P : ι → Type} [∀ i, Group (P i)] [∀ i, TopologicalSpace (P i)]
    [∀ i, IsTopologicalGroup (P i)] [∀ i, CompactSpace (P i)] [∀ i, T2Space (P i)]
    [∀ i, TotallyDisconnectedSpace (P i)]
    (f : ∀ i, G →* P i) (hc : ∀ i, Continuous (f i))
    (hs : ∀ i, Function.Surjective (f i))
    (sep : ∀ i j, i ≠ j → ∀ (Q : Type) [Group Q] [Finite Q] [IsSimpleGroup Q]
      (a : P i →* Q) (b : P j →* Q), Function.Surjective a → Function.Surjective b →
      IsOpen (a.ker : Set (P i)) → IsOpen (b.ker : Set (P j)) → False) :
    Function.Surjective (fun g i => f i g) := by
  classical
  let K (s : Finset ι) := ⨅ j ∈ s, (f j).ker
  have hmem (s : Finset ι) (x : G) : x ∈ K s ↔ ∀ j ∈ s, f j x = 1 := by
    simp only [K, Subgroup.mem_iInf, MonoidHom.mem_ker]
  have hclosed (s : Finset ι) : IsClosed (K s : Set G) := by
    simp only [K, Subgroup.coe_iInf]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (hc j) continuous_const
  have hsur : ∀ s : Finset ι, ∀ i ∉ s, Function.Surjective ((f i).domRestrict (K s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro i _ y
      obtain ⟨x, hx⟩ := hs i y
      exact ⟨⟨x, (hmem ∅ x).mpr (by simp)⟩, hx⟩
    | @insert j s hj ih =>
      intro i hi
      obtain ⟨hne, hi'⟩ := not_or.mp (mt Finset.mem_insert.mpr hi)
      let N := (K (insert j s)).map (f i)
      suffices he : N = ⊤ by
        intro y
        obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp (show y ∈ N from he.symm ▸ Subgroup.mem_top y)
        exact ⟨⟨x, hx⟩, hxy⟩
      by_contra hn
      have hnormal : (K (insert j s)).Normal :=
        Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun _ => inferInstance
      have : N.Normal := hnormal.map _ (hs i)
      have hcN : IsClosed (N : Set (P i)) :=
        (hclosed (insert j s)).isCompact.image (hc i) |>.isClosed
      obtain ⟨M, hM, hNM, ho, hfin, hsimple⟩ := simpleQuotient N hcN hn
      let q := QuotientGroup.mk' M
      have hq : IsOpen (q.ker : Set (P i)) := by
        rwa [show q.ker = M from QuotientGroup.ker_mk' M]
      let fj := (f j).domRestrict (K s)
      let g := q.comp ((f i).domRestrict (K s))
      have hg : fj.ker ≤ g.ker := by
        intro x hx
        have hx' : (x : G) ∈ K (insert j s) := by
          apply (hmem _ _).mpr
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hx
          · exact (hmem _ _).mp x.property k hk
        change f i x ∈ q.ker
        rw [show q.ker = M from QuotientGroup.ker_mk' M]
        exact hNM (Subgroup.mem_map.mpr ⟨x, hx', rfl⟩)
      have : CompactSpace (K s) := isCompact_iff_compactSpace.mp (hclosed s).isCompact
      obtain ⟨b, hb, hbopen⟩ := factorQuotient fj g ((hc j).comp continuous_subtype_val)
        (ih j hj) ((QuotientGroup.mk'_surjective M).comp (ih i hi'))
        (hq.preimage ((hc i).comp continuous_subtype_val)) hg
      exact sep i j hne (P i ⧸ M) q b (QuotientGroup.mk'_surjective M) hb hq hbopen
  intro y
  have hfinite (s : Finset ι) : ∃ x, ∀ i ∈ s, f i x = y i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨z, hz⟩ := hsur s i hi (y i * (f i x)⁻¹)
      refine ⟨z * x, fun j hj => ?_⟩
      rw [map_mul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (congrArg (· * f _ x) hz).trans (inv_mul_cancel_right _ _)
      · rw [(hmem s z).mp z.property j hj, one_mul, hx j hj]
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty (t := fun i => {x | f i x = y i})
    (fun i => isClosed_eq (hc i) continuous_const) (by
      intro s
      obtain ⟨x, hx⟩ := hfinite s
      exact ⟨x, Set.mem_iInter₂.mpr hx⟩)
  exact ⟨x, funext (Set.mem_iInter.mp hx)⟩

/-- Sections 9.5 and 13.7. A closed subgroup of a topologically perfect group
which surjects through a central covering already contains the entire center
and equals the whole group. -/
theorem sec9_5_central_lift_proof {G Q : Type} [Group G] [Group Q] [TopologicalSpace G]
    [IsTopologicalGroup G] (p : G →* Q) (hker : p.ker ≤ Subgroup.center G)
    (H : Subgroup G) (hc : IsClosed (H : Set G)) (hs : Function.Surjective (p.comp H.subtype))
    (hp : (commutator G).topologicalClosure = ⊤) : H = ⊤ := by
  have split (x : G) : ∃ a ∈ H, ∃ z ∈ Subgroup.center G, x = a * z := by
    obtain ⟨a, ha⟩ := hs (p x)
    change p a = p x at ha
    refine ⟨a, a.property, (a : G)⁻¹ * x, hker ?_, (mul_inv_cancel_left _ _).symm⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, ha, inv_mul_cancel]
  have conj (a z b : G) (hz : z ∈ Subgroup.center G) :
      a * z * b * (a * z)⁻¹ = a * b * a⁻¹ := by
    rw [mul_inv_rev, mul_assoc a z b, ← Subgroup.mem_center_iff.mp hz b,
      ← mul_assoc a b z, mul_assoc (a * b) z, mul_inv_cancel_left]
  apply top_unique
  rw [← hp]
  apply Subgroup.topologicalClosure_minimal _ _ hc
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  obtain ⟨a, ha, z, hz, rfl⟩ := split x
  obtain ⟨b, hb, w, hw, rfl⟩ := split y
  rw [commutatorElement_def, conj a z _ hz, mul_assoc a _ a⁻¹, mul_assoc b w a⁻¹,
    ← Subgroup.mem_center_iff.mp hw a⁻¹, ← mul_assoc b a⁻¹ w, ← mul_assoc a _ w,
    ← mul_assoc a b a⁻¹, mul_inv_rev,
    mul_assoc (_ * a⁻¹) w, mul_inv_cancel_left]
  exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)

/-- Section 4.7. Any proper closed normal subgroup would survive in a nontrivial
finite solvable quotient. Its commutator has open preimage, so density forces
this quotient to be perfect, which is impossible. -/
theorem sec4_7_perfect_prosolvable_proof {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hperf : (commutator G).topologicalClosure = ⊤)
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    (hsolv : ∀ (U : Subgroup G) [U.Normal], IsOpen (U : Set G) → N ≤ U → Group.IsSolvable (G ⧸ U)) :
    N = ⊤ := by
  by_contra hn
  obtain ⟨M, hM, hNM, ho, _, hs⟩ := simpleQuotient N hN hn
  have hsol := hsolv M ho hNM
  let q := QuotientGroup.mk' M
  let D := commutator (G ⧸ M)
  have hsur := QuotientGroup.mk'_surjective M
  have hq : (commutator G).map q = D := map_commutator_of_surjective hsur
  have hopen : IsOpen (D.comap q : Set G) :=
    Subgroup.isOpen_mono (QuotientGroup.le_comap_mk' M D) ho
  have hle := (commutator G).topologicalClosure_minimal
    (Subgroup.map_le_iff_le_comap.mp hq.le) ((D.comap q).isClosed_of_isOpen hopen)
  rw [hperf, ← Subgroup.map_le_iff_le_comap, Subgroup.map_top, MonoidHom.range_eq_top.mpr hsur]
    at hle
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial (G := G ⧸ M)).not_ge hle

end SpinBigImage
