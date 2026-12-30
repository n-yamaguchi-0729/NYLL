/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointAction
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SchemesEtalePoint.Basic
public import Nyll.EtaleFundamentalGroups.ContinuousActions.TopCatCompat
public import Nyll.SchemeTheory.FiniteEtale.Basic

/-!
# The geometric fiber as a continuous Galois set

This file constructs the forward functor in Stacks Project, Tag `03QR`.
For a separable closure `K/k`, an étale `k`-scheme is sent to its set of
geometric points, with the discrete topology and the natural continuous
action of `K ≃ₐ[k] K` by precomposition.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Limits MorphismProperty
open scoped AlgebraicGeometry.FiniteEtale

namespace AlgebraicGeometry.Scheme.Etale

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]

/-- The Galois action on geometric points is precomposition by the
corresponding automorphism of `Spec K`. -/
local instance geometricFiberMulAction
    (X : (Spec (.of k)).Etale) : MulAction (K ≃ₐ[k] K) (Over.mk (ξ k K) ⟶ X.toComma) :=
  FiniteEtale.fieldPointMulAction k K X.toComma

omit [IsSepClosure k K] in
@[simp]
private lemma geometricFiber_smul_left (X : (Spec (.of k)).Etale)
    (g : K ≃ₐ[k] K) (x : Over.mk (ξ k K) ⟶ X.toComma) :
    (g • x).left = Spec.map (CommRingCat.ofHom (g : K →+* K)) ≫ x.left :=
  FiniteEtale.fieldPointMulAction_left k K X.toComma g x

/-- Geometric fibers are given the discrete topology. -/
local instance geometricFiberTopologicalSpace (X : (Spec (.of k)).Etale) :
    TopologicalSpace (Over.mk (ξ k K) ⟶ X.toComma) :=
  ⊥

local instance geometricFiberDiscreteTopology (X : (Spec (.of k)).Etale) :
    DiscreteTopology (Over.mk (ξ k K) ⟶ X.toComma) :=
  discreteTopology_bot _

/-- Transport continuity from the Stacks Galois set across the discrete
equivariant bijection to the actual fiber over the chosen point. -/
local instance geometricFiberContinuousSMul (X : (Spec (.of k)).Etale) :
    ContinuousSMul (K ≃ₐ[k] K) (Over.mk (ξ k K) ⟶ X.toComma) := by
  obtain ⟨E, e, _, equivariant⟩ := etaleEquivalenceContinuousGSet k K
  let S := E.functor.obj X
  let : HasForget₂ (Type u) TopCat.{u} :=
    { forget₂ := TopCat.discrete, forget_comp := rfl }
  let : TopologicalSpace S.obj.obj.V := ⊥
  have : DiscreteTopology S.obj.obj.V := discreteTopology_bot _
  let i : S.obj.obj.V ≃ (Over.mk (ξ k K) ⟶ X.toComma) := e X
  have act : Continuous (fun p : (K ≃ₐ[k] K) × S.obj.obj.V =>
      ConcreteCategory.hom (S.obj.obj.ρ p.1).asHom p.2) :=
    (Action.isContinuous_def (V := Type u) (G := K ≃ₐ[k] K) S.obj.obj).mp S.obj.property
  have forward : Continuous i := continuous_of_discreteTopology
  have back : Continuous i.symm := continuous_of_discreteTopology
  constructor
  refine (forward.comp (act.comp (continuous_fst.prodMk (back.comp continuous_snd)))).congr ?_
  rintro ⟨g, x⟩
  apply Over.OverMorphism.ext
  change (i (ConcreteCategory.hom (S.obj.obj.ρ g).asHom (i.symm x))).left = (g • x).left
  rw [geometricFiber_smul_left]
  exact (equivariant X g (i.symm x)).trans
    (congrArg (fun y : Over.mk (ξ k K) ⟶ X.toComma =>
      Spec.map (CommRingCat.ofHom (g : K →+* K)) ≫ y.left) (i.apply_symm_apply x))

/-- The forward functor in Tag `03QR`: an étale `k`-scheme is sent to its
discrete continuous set of `K`-valued geometric points. -/
@[stacks 03QR "the geometric-fiber functor from étale schemes to discrete continuous Galois sets"]
noncomputable def geometricFiber :
    (Spec (.of k)).Etale ⥤ DiscreteContAction TopCat (K ≃ₐ[k] K) := by
  let actionFunctor :
      (Spec (.of k)).Etale ⥤ Action TopCat (K ≃ₐ[k] K) :=
    { obj := fun X ↦
        { V := TopCat.of (Over.mk (ξ k K) ⟶ X.toComma)
          ρ :=
            { toFun := fun g ↦ End.of (TopCat.ofHom
                ⟨fun x ↦ g • x, continuous_of_discreteTopology⟩)
              map_one' := by
                apply End.ext
                apply TopCat.ext
                intro x
                exact one_smul _ x
              map_mul' := by
                intro g h
                apply End.ext
                apply TopCat.ext
                intro x
                exact mul_smul g h x } }
      map := fun {X Y} f ↦
        { hom := TopCat.ofHom
            ⟨fun x ↦ x ≫ f.hom, continuous_of_discreteTopology⟩
          comm := fun g ↦ by
            apply TopCat.ext
            intro x
            apply Over.OverMorphism.ext
            change
              (Spec.map (CommRingCat.ofHom (g : K →+* K)) ≫ x.left) ≫ f.hom.left =
                Spec.map (CommRingCat.ofHom (g : K →+* K)) ≫
                  (x.left ≫ f.hom.left)
            exact Category.assoc _ _ _ }
      map_id := fun X ↦ by
        apply Action.hom_ext
        apply TopCat.ext
        intro x
        exact Category.comp_id x
      map_comp := fun f g ↦ by
        apply Action.hom_ext
        apply TopCat.ext
        intro x
        exact (Category.assoc x f.hom g.hom).symm }
  let continuousFunctor :
      (Spec (.of k)).Etale ⥤ ContAction TopCat (K ≃ₐ[k] K) :=
    ObjectProperty.lift _ actionFunctor (fun X ↦ by
      apply (Action.isContinuous_def (actionFunctor.obj X)).2
      change Continuous (fun p :
        (K ≃ₐ[k] K) × (Over.mk (ξ k K) ⟶ X.toComma) ↦ p.1 • p.2)
      exact continuous_smul)
  exact ObjectProperty.lift _ continuousFunctor (fun X ↦ by
    change DiscreteTopology (Over.mk (ξ k K) ⟶ X.toComma)
    infer_instance)

end AlgebraicGeometry.Scheme.Etale
