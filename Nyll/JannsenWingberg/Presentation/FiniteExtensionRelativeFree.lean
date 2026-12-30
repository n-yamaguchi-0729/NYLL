/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModel

/-!
# The single additional wild relation for all finite-extension parameters

The relative free source first imposes only the tame relation and the pro-`p`
wild condition. Its map to the full model has exactly the closed normal closure
of the displayed wild relator as kernel.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.Presentations ProCGroups.Generation

variable (p : ℕ) [Fact p.Prime] (f n : ℕ)

/-- The relative free source before imposing the wild relator. -/
abbrev RelativeFree : Type :=
  ProPResidual.Quotient p (wild n) {freeTameRelator p f n}

/-- The original free group projects continuously onto the relative free source. -/
def relativeProjection : Free n →ₜ* RelativeFree p f n :=
  ProPResidual.mk p (wild n) {freeTameRelator p f n}

/-- The marked generating family of the relative free source. -/
def relativeGenerator (i : Generator n) : RelativeFree p f n :=
  relativeProjection p f n (FreeProfinite.of i)

/-- The original tame generators already satisfy their residue-degree relation
before the wild relator is imposed. -/
theorem relativeGenerator_tame_relation :
    TamePresentation.relator (p ^ f) (relativeGenerator p f n (Sum.inl .frobenius))
      (relativeGenerator p f n (Sum.inl .inertia)) = 1 :=
  (TamePresentation.map_relator (relativeProjection p f n).toMonoidHom (p ^ f) _ _).symm.trans
    (ProPResidual.mk_relator p (wild n) {freeTameRelator p f n} (Set.mem_singleton _))

/-- The full tame group acts through its original two marked generators in
the relative free source, for every wild rank and residue degree. -/
def relativeTameSection : TamePresentation.Carrier (p ^ f) →ₜ* RelativeFree p f n :=
  TamePresentation.lift (p ^ f) (relativeGenerator p f n (Sum.inl .frobenius))
    (relativeGenerator p f n (Sum.inl .inertia))
    ((TamePresentation.relator_eq_one_iff (p ^ f) _ _).mp
      (relativeGenerator_tame_relation p f n))

/-- The relative tame section keeps the original Frobenius. -/
@[simp] theorem relativeTameSection_sigma :
    relativeTameSection p f n (TamePresentation.sigma (p ^ f)) =
      relativeGenerator p f n (Sum.inl .frobenius) :=
  TamePresentation.lift_sigma (p ^ f) _ _ _

/-- The relative tame section keeps the original inertia generator. -/
@[simp] theorem relativeTameSection_tau :
    relativeTameSection p f n (TamePresentation.tau (p ^ f)) =
      relativeGenerator p f n (Sum.inl .inertia) :=
  TamePresentation.lift_tau (p ^ f) _ _ _

/-- A map from the relative free source is determined by its full marked
family, including all `n + 1` wild generators. -/
theorem relativeHom_ext {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    {φ ψ : RelativeFree p f n →ₜ* G}
    (h : ∀ i, φ (relativeGenerator p f n i) = ψ (relativeGenerator p f n i)) : φ = ψ := by
  apply continuousMonoidHom_ext_of_topologicallyGenerates
    (X := Set.range ((relativeProjection p f n) ∘
      (FreeProfinite.of : Generator n → Free n)))
  · rw [Set.range_comp]
    exact topologicallyGenerates_image_of_continuousMonoidHom_surjective
      (relativeProjection p f n) (ProPResidual.mk_surjective p (wild n) {freeTameRelator p f n})
      (FreeProfinite.topologicallyGenerates_range_of (Generator n))
  · rintro _ ⟨i, rfl⟩
    exact h i

section Lift

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Arbitrary images of all wild generators extend through the original
relative free source when their normal closure is pro-`p` and the two tame
images satisfy the residue-degree relation. -/
def relativeLift (v : Generator n → G)
    (ht : TamePresentation.relator (p ^ f) (v (Sum.inl .frobenius))
      (v (Sum.inl .inertia)) = 1)
    (hw : ProC.HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (Set.range (fun i : Fin (n + 1) => v (Sum.inr i))))) :
    RelativeFree p f n →ₜ* G := by
  let φ := FreeProfinite.lift v
  refine ProPResidual.lift p (wild n) {freeTameRelator p f n} φ ?_ ?_
  · intro r hr
    obtain rfl := Set.mem_singleton_iff.mp hr
    change φ (TamePresentation.relator (p ^ f) (FreeProfinite.of (Sum.inl .frobenius))
      (FreeProfinite.of (Sum.inl .inertia))) = 1
    rw [show φ (TamePresentation.relator (p ^ f) (FreeProfinite.of (Sum.inl .frobenius))
        (FreeProfinite.of (Sum.inl .inertia))) = TamePresentation.relator (p ^ f)
        (φ (FreeProfinite.of (Sum.inl .frobenius)))
        (φ (FreeProfinite.of (Sum.inl .inertia))) from
      TamePresentation.map_relator φ.toMonoidHom (p ^ f) _ _]
    simpa only [φ, FreeProfinite.lift_of] using ht
  · have hImage : φ '' wild n =
        Set.range (fun i : Fin (n + 1) => v (Sum.inr i)) := by
      rw [wild, ← Set.range_comp]
      simp only [Function.comp_def, φ, FreeProfinite.lift_of]
    rw [hImage]
    exact hw

/-- The relative lift retains every prescribed tame and wild value. -/
@[simp] theorem relativeLift_generator (v : Generator n → G)
    (ht : TamePresentation.relator (p ^ f) (v (Sum.inl .frobenius))
      (v (Sum.inl .inertia)) = 1)
    (hw : ProC.HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (Set.range (fun i : Fin (n + 1) => v (Sum.inr i)))))
    (i : Generator n) :
    relativeLift p f n v ht hw (relativeGenerator p f n i) = v i := by
  rw [relativeGenerator, relativeProjection, relativeLift, ProPResidual.lift_mk,
    FreeProfinite.lift_of]

end Lift

variable (s : ℕ) (g : ℤ_[p]ˣ)
  (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)

/-- The one additional wild relator, viewed in the relative free source. -/
def relativeWildRelator : RelativeFree p f n :=
  relativeProjection p f n (freeWildRelator p f n s g β a b)

/-- The projected word is exactly the manuscript's word on the relative generators. -/
theorem relativeWildRelator_eq :
    relativeWildRelator p f n s g β a b = wildRelator p f n s g β a b
      (relativeGenerator p f n (Sum.inl .frobenius))
      (relativeGenerator p f n (Sum.inl .inertia))
      (wildSequence n (relativeGenerator p f n)) := by
  have hseq : (fun i => relativeProjection p f n (wildSequence n FreeProfinite.of i)) =
      wildSequence n (relativeGenerator p f n) := by
    funext i
    exact map_wildSequence (relativeProjection p f n).toMonoidHom n FreeProfinite.of i
  have hmap := map_wildRelator p (relativeProjection p f n) f n s g β a b
    (FreeProfinite.of (Sum.inl .frobenius)) (FreeProfinite.of (Sum.inl .inertia))
    (wildSequence n FreeProfinite.of)
  rw [hseq] at hmap
  exact hmap

/-- Evaluation through the relative universal property keeps the complete
displayed relator, with its Frobenius unit, inverse-character lifts, depth,
wild rank, and both parity choices. -/
theorem relativeLift_relativeWildRelator
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (v : Generator n → G)
    (ht : TamePresentation.relator (p ^ f) (v (Sum.inl .frobenius))
      (v (Sum.inl .inertia)) = 1)
    (hw : ProC.HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (Set.range (fun i : Fin (n + 1) => v (Sum.inr i))))) :
    relativeLift p f n v ht hw (relativeWildRelator p f n s g β a b) =
      wildRelator p f n s g β a b (v (Sum.inl .frobenius)) (v (Sum.inl .inertia))
        (wildSequence n v) := by
  let φ := relativeLift p f n v ht hw
  have hv : (fun i : Generator n => φ (relativeGenerator p f n i)) = v := by
    funext i
    exact relativeLift_generator p f n v ht hw i
  have hseq : (fun i => φ (wildSequence n (relativeGenerator p f n) i)) =
      wildSequence n v := by
    funext i
    exact (map_wildSequence φ.toMonoidHom n (relativeGenerator p f n) i).trans
      (congrArg (fun w => wildSequence n w i) hv)
  change φ (relativeWildRelator p f n s g β a b) = _
  rw [relativeWildRelator_eq, map_wildRelator, hseq]
  simp only [φ, relativeLift_generator]

/-- The projection imposing the one additional wild relation. -/
def fromRelativeFree : RelativeFree p f n →ₜ* Carrier p f n s g β a b :=
  ProCGroups.QuotientGroup.mapContinuousMonoidHom (ContinuousMonoidHom.id (Free n)) <| by
    change ProPResidual.kernel p (wild n) {freeTameRelator p f n} ≤
      ProPResidual.kernel p (wild n) (relators p f n s g β a b)
    unfold ProPResidual.kernel
    apply closedNormalClosure_le_closed_normal (closedNormalClosure_isClosed _)
    exact (Set.union_subset_union (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      le_rfl).trans (subset_closedNormalClosure _)

/-- The projection agrees with the original full-model projection on every representative. -/
theorem fromRelativeFree_mk (x : Free n) :
    fromRelativeFree p f n s g β a b (relativeProjection p f n x) =
      ProPResidual.mk p (wild n) (relators p f n s g β a b) x := rfl

/-- Imposing the single additional wild relation is surjective. -/
theorem fromRelativeFree_surjective : Function.Surjective (fromRelativeFree p f n s g β a b) := by
  intro x
  obtain ⟨y, rfl⟩ := ProPResidual.mk_surjective p (wild n) (relators p f n s g β a b) x
  exact ⟨relativeProjection p f n y, rfl⟩

/-- The kernel is exactly the closed normal closure of the one displayed wild relator. -/
theorem fromRelativeFree_ker :
    (fromRelativeFree p f n s g β a b).toMonoidHom.ker =
      closedNormalClosure {relativeWildRelator p f n s g β a b} := by
  let ρ := relativeProjection p f n
  let N := closedNormalClosure
    ({relativeWildRelator p f n s g β a b} : Set (RelativeFree p f n))
  have hNormal : N.Normal := inferInstanceAs
    ((closedNormalClosure {relativeWildRelator p f n s g β a b}).Normal)
  have hN : IsClosed (N : Set (RelativeFree p f n)) := closedNormalClosure_isClosed _
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := ProPResidual.mk_surjective p (wild n) {freeTameRelator p f n} x
    have hy : y ∈ ProPResidual.kernel p (wild n) (relators p f n s g β a b) :=
      (QuotientGroup.eq_one_iff
        (N := ProPResidual.kernel p (wild n) (relators p f n s g β a b)) y).mp
        (MonoidHom.mem_ker.mp hx)
    have hK : ProPResidual.kernel p (wild n) (relators p f n s g β a b) ≤
        N.comap ρ.toMonoidHom := by
      unfold ProPResidual.kernel
      refine @closedNormalClosure_le_closed_normal _ _ _ _ _ (N.comap ρ.toMonoidHom)
        (hNormal.comap ρ.toMonoidHom) (hN.preimage (map_continuous ρ)) ?_
      intro z hz
      change ρ z ∈ N
      rcases hz with hz | hz
      · rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact (ProPResidual.mk_relator p (wild n) {freeTameRelator p f n}
            (Set.mem_singleton _)).symm ▸ N.one_mem
        · obtain rfl := Set.mem_singleton_iff.mp hz
          exact subset_closedNormalClosure _ (Set.mem_singleton _)
      · have hz' : z ∈ ProPResidual.kernel p (wild n) {freeTameRelator p f n} :=
          subset_closedNormalClosure _ (Or.inr hz)
        have hz1 : ρ z = 1 :=
          (QuotientGroup.eq_one_iff
            (N := ProPResidual.kernel p (wild n) {freeTameRelator p f n}) z).mpr hz'
        exact hz1.symm ▸ N.one_mem
    exact hK hy
  · apply closedNormalClosure_le_closed_normal
      (ContinuousMonoidHom.isClosed_ker (fromRelativeFree p f n s g β a b))
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    apply MonoidHom.mem_ker.mpr
    change ProPResidual.mk p (wild n) (relators p f n s g β a b)
      (freeWildRelator p f n s g β a b) = 1
    exact ProPResidual.mk_relator p (wild n) (relators p f n s g β a b)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The full model is the relative free source modulo the closed normal closure of its
single wild relator, by a continuous equivalence preserving every quotient representative. -/
theorem exists_relativePresentationEquiv :
    ∃ e : (RelativeFree p f n ⧸
        closedNormalClosure {relativeWildRelator p f n s g β a b}) ≃ₜ*
        Carrier p f n s g β a b,
      ∀ x, e (QuotientGroup.mk'
        (closedNormalClosure {relativeWildRelator p f n s g β a b}) x) =
          fromRelativeFree p f n s g β a b x := by
  let π := fromRelativeFree p f n s g β a b
  let N := closedNormalClosure {relativeWildRelator p f n s g β a b}
  have hker : N = π.toMonoidHom.ker := (fromRelativeFree_ker p f n s g β a b).symm
  let e₀ : (RelativeFree p f n ⧸ N) ≃* Carrier p f n s g β a b :=
    (QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective π.toMonoidHom
        (fromRelativeFree_surjective p f n s g β a b))
  have heval (x : RelativeFree p f n) : e₀ (QuotientGroup.mk' N x) = π x := by
    change (QuotientGroup.quotientKerEquivOfSurjective π.toMonoidHom
      (fromRelativeFree_surjective p f n s g β a b))
        ((QuotientGroup.quotientMulEquivOfEq hker) (QuotientGroup.mk x)) = π x
    rw [QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  have hπcont : Continuous (fun x : RelativeFree p f n => π x) := map_continuous π
  have hcont : Continuous (e₀.toMonoidHom :
      (RelativeFree p f n ⧸ N) → Carrier p f n s g β a b) := by
    rw [MulEquiv.coe_toMonoidHom]
    apply (QuotientGroup.isQuotientMap_mk (G := RelativeFree p f n) (N := N)).continuous_iff.2
    change Continuous (fun x => e₀ (QuotientGroup.mk' N x))
    simpa only [heval] using hπcont
  have hbij : Function.Bijective (e₀.toMonoidHom :
      (RelativeFree p f n ⧸ N) → Carrier p f n s g β a b) := by
    rw [MulEquiv.coe_toMonoidHom]
    exact e₀.bijective
  refine ⟨ContinuousMulEquiv.ofBijectiveCompactToT2 e₀.toMonoidHom hcont hbij, ?_⟩
  intro x
  rw [ContinuousMulEquiv.ofBijectiveCompactToT2_apply, MulEquiv.coe_toMonoidHom]
  exact heval x

end JannsenWingberg.FiniteExtensionModel
