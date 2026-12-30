module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Surjectivity
public import Nyll.SchemeTheory.RingTheory.Reduced.GeometricallyUnibranch
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.GeometricallyUnibranch

/-!
# Fundamental group surjections for geometrically unibranch schemes

Both original conclusions of Stacks Project, Lemma 58.10.7 (Tag 0BQI),
for arbitrary irreducible geometrically unibranch schemes. The hypotheses
use the normalization definition at every actual scheme stalk. Both maps
are the existing fundamentalGroupHom attached to the literal open immersion
and the literal generic residue-field morphism.

Stacks handles the generic stalk and descent of sections along universal
homeomorphisms (Tags 04DF and 0BTY). To allow a separably closed field of
definition, pass through full faithfulness of base change (Tag 0BN6).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Every nonempty open and the generic point of an irreducible geometrically
unibranch scheme induce surjections on the actual étale fundamental groups. -/
@[stacks 0BQI]
theorem irreducible_geometricallyUnibranch_fundamentalGroup_surjections
    {X : Scheme.{u}} [IrreducibleSpace X]
    (hX : ∀ x : X, IsLocalRing.IsGeometricallyUnibranch (X.presheaf.stalk x)) :
    (∀ (U : X.Opens), (U : Set X).Nonempty →
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
        (ξ : Spec (.of Ω) ⟶ U.toScheme),
        Function.Surjective (fundamentalGroupHom U.ι ξ)) ∧
    (∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
      (ξ : Spec (.of Ω) ⟶ Spec (X.residueField (genericPoint X))),
      Function.Surjective
        (fundamentalGroupHom (X.fromSpecResidueField (genericPoint X)) ξ)) := by
  have h : AlgebraicGeometry.IsGeometricallyUnibranch X := by
    intro x
    apply (AlgebraicGeometry.isGeometricallyUnibranch_iff_isGeometricallyUnibranchRing
      (X.presheaf.stalk x)).mp
    obtain ⟨hd, hl, hp⟩ := hX x
    exact ⟨⟨hd, hl⟩, fun _ _ => hp⟩
  have transfer {S : Scheme.{u}} [ConnectedSpace S] (j : S ⟶ X)
      (hff : Nonempty (finiteEtaleBaseChange j).FullyFaithful)
      {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ S) :
      Function.Surjective (fundamentalGroupHom j ξ) := by
    obtain ⟨ff⟩ := hff
    change Function.Surjective (autHomOfCompIso (pullback j) (pullbackFiberIso j ξ))
    apply ((autHomOfCompIso_surjective_tfae
      (fiber (ξ ≫ j)) (fiber ξ) (pullback j) (pullbackFiberIso j ξ)).out 2 1).mp
    exact ⟨(equivStacks X).fullyFaithfulFunctor.comp
      (ff.comp (equivStacks S).fullyFaithfulInverse)⟩
  constructor
  · intro U hU Ω _ _ ξ
    have : Nonempty U := hU.to_subtype
    have : Nonempty U.toScheme := by
      obtain ⟨u, hu⟩ := hU
      exact ⟨⟨u, hu⟩⟩
    have : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
    exact transfer U.ι (nonempty_fullyFaithful_finiteEtaleBaseChange_opensι X h U) ξ
  · intro Ω _ _ ξ
    let S : Scheme.{u} := Spec (X.residueField (genericPoint X))
    let j : S ⟶ X := X.fromSpecResidueField (genericPoint X)
    let x : GeometricPoint S :=
      { residueField := AlgebraicClosure Ω
        hom := Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω))) ≫ ξ }
    let d := galoisFunctorDataOfFiberIso
      (finiteEtaleFiberFintypeFunctor X (x.map j)) (finiteEtaleFiberFintypeFunctor S x)
      (finiteEtaleBaseChange j) (finiteEtaleFiberFintypeFunctorBaseChangeIso j x)
    have hd : Function.Surjective d.hom := by
      intro ρ
      obtain ⟨σ, hσ⟩ :=
        surjective_etaleFundamentalGroupMap_fromSpecResidueField_of_isGeometricallyUnibranch
          X h x (autMulEquivEtaleFundamentalGroup X (x.map j) ρ)
      refine ⟨(autMulEquivEtaleFundamentalGroup S x).symm σ, ?_⟩
      apply (autMulEquivEtaleFundamentalGroup X (x.map j)).injective
      rw [autMulEquivEtaleFundamentalGroup_galoisFunctorData_hom j x d,
        MulEquiv.apply_symm_apply]
      exact hσ
    have _gX := isGaloisCategory_setValuedFiberFunctor_finiteEtaleFiberFintypeFunctor X (x.map j)
    have _gS := isGaloisCategory_setValuedFiberFunctor_finiteEtaleFiberFintypeFunctor S x
    have ht := surjective_inducedHom_tfae_of_fiberIso
      (finiteEtaleFiberFintypeFunctor X (x.map j)) (finiteEtaleFiberFintypeFunctor S x)
      (finiteEtaleBaseChange j) (exactFunctor_finiteEtaleBaseChange j x)
      (finiteEtaleFiberFintypeFunctorBaseChangeIso j x)
      (finiteEtaleOverTerminal X) (finiteEtaleOverTerminal S)
      (MorphismProperty.Over.mkIdTerminal _ _) (MorphismProperty.Over.mkIdTerminal _ _)
    exact transfer j ((ht.out 1 2).mp hd) ξ

end AlgebraicGeometry.FiniteEtale
