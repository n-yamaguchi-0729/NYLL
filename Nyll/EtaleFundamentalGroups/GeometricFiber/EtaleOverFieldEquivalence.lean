/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ContinuousGaloisSet
public import Nyll.EtaleFundamentalGroups.ContinuousActions.TopCatCompat
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EssentialImage
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SchemesEtalePoint.Basic

/-!
# Étale schemes over a field and discrete Galois sets

Stacks Tag 03QR gives an equivalence equipped with natural equivariant bijections
to geometric points. Forgetting the topology on a discrete space is fully faithful.
After this change of category those bijections identify the Stacks functor with
the geometric fiber at the chosen separable closure.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Etale

section DiscreteCarrier

variable {G : Type u} [Group G] [TopologicalSpace G]

private abbrev carrier (S : DiscreteContAction TopCat.{u} G) : TopCat.{u} :=
  (forget₂ (DiscreteContAction TopCat.{u} G) TopCat).obj S

/-- The topology used by the Stacks category is the bottom topology on the same carrier. -/
private def asGSet (S : DiscreteContAction TopCat.{u} G) : ContinuousGSet.{u, u} G := by
  let X := (forget₂ (DiscreteContAction TopCat.{u} G) TopCat).obj S
  have d : DiscreteTopology X := S.property
  let : MulAction G X := DiscreteContAction.carrierMulAction S
  refine ContinuousGSet.ofMulAction G X ?_
  change @ContinuousSMul G X (inferInstance : SMul G X) _ ⊥
  rw [← @DiscreteTopology.eq_bot X _ d]
  exact S.obj.property

variable (G) in
private def underlyingGSet :
    DiscreteContAction TopCat.{u} G ⥤ ContinuousGSet.{u, u} G where
  obj := asGSet
  map {S T} f := (ContinuousGSet.homEquiv (asGSet S) (asGSet T)).symm
    ⟨fun x => f.hom.hom.hom x, fun g x => ConcreteCategory.congr_hom (f.hom.hom.comm g) x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem underlyingGSet_faithful : (underlyingGSet G).Faithful where
  map_injective {S T} f g h := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    apply TopCat.ext
    intro x
    exact congrArg (fun a : asGSet S ⟶ asGSet T =>
      (ContinuousGSet.homEquiv (asGSet S) (asGSet T) a).val x) h

private theorem underlyingGSet_full : (underlyingGSet G).Full where
  map_surjective {S T} f := by
    let q := ContinuousGSet.homEquiv (asGSet S) (asGSet T) f
    have : DiscreteTopology (carrier S) := S.property
    let a : carrier S ⟶ carrier T :=
      TopCat.ofHom ⟨q.val, continuous_of_discreteTopology (α := carrier S)⟩
    let m : S.obj.obj ⟶ T.obj.obj :=
      { hom := a
        comm := fun g => by
          apply TopCat.ext
          intro x
          exact q.property g x }
    refine ⟨ObjectProperty.homMk (ObjectProperty.homMk m), ?_⟩
    exact (ContinuousGSet.homEquiv (asGSet S) (asGSet T)).symm_apply_apply f

end DiscreteCarrier

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]

private theorem geometricFiber_equivalence : (geometricFiber k K).IsEquivalence := by
  obtain ⟨E, e, natural, equivariant⟩ := etaleEquivalenceContinuousGSet k K
  let U := underlyingGSet (K ≃ₐ[k] K)
  let F := geometricFiber k K
  let i : E.functor ≅ F ⋙ U := NatIso.ofComponents (fun X => by
    refine ObjectProperty.isoMk _ (ObjectProperty.isoMk _ ?_)
    refine Action.mkIso (e X).toIso ?_
    intro g
    apply ConcreteCategory.hom_ext
    intro x
    apply Over.OverMorphism.ext
    exact equivariant X g x) (fun f => by
      apply ObjectProperty.hom_ext
      apply ObjectProperty.hom_ext
      apply Action.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      exact natural f x)
  have : (F ⋙ U).IsEquivalence := Functor.isEquivalence_of_iso i
  have : U.Faithful := underlyingGSet_faithful
  have : U.Full := underlyingGSet_full
  have : U.EssSurj := by
    constructor
    intro X
    exact ⟨F.obj ((F ⋙ U).objPreimage X), ⟨(F ⋙ U).objObjPreimageIso X⟩⟩
  have : U.IsEquivalence := {}
  exact Functor.isEquivalence_of_comp_right F U

/-- The equivalence with geometric fiber as its forward functor. -/
@[stacks 03QR "The equivalence for discrete continuous actions in TopCat."]
noncomputable opaque equivDiscreteContAction :
    (Spec (.of k)).Etale ≌
      DiscreteContAction TopCat (K ≃ₐ[k] K) :=
  have : (geometricFiber k K).IsEquivalence := geometricFiber_equivalence k K
  (geometricFiber k K).asEquivalence

instance geometricFiberIsEquivalence :
    (geometricFiber k K).IsEquivalence :=
  geometricFiber_equivalence k K

end AlgebraicGeometry.Scheme.Etale
