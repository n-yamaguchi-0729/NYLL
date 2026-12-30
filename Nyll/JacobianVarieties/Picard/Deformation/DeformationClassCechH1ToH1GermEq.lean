/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumber
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassCrossSections
public import Nyll.AlgebraicCurves.Cohomology.CechH1ToH1MkEqCechH1ToH1Mk
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.GermToFunctionFieldInfMemLSpaceOnInterPlacesOf
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! Independence of the first cohomology germ from the chosen cover. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

/-- The three opens need only have a common nonempty subopen. -/
theorem germ_sum {X : Scheme.{u}} [IrreducibleSpace X]
    {U V W T : X.Opens} [Nonempty U] [Nonempty V] [Nonempty W] [Nonempty T]
    {a : Γ(X, U)} {b : Γ(X, V)} {d : Γ(X, W)}
    {p : T ≤ U} {q : T ≤ V} {r : T ≤ W}
    (eq : (X.presheaf.map (homOfLE p).op).hom a =
      (X.presheaf.map (homOfLE q).op).hom b + (X.presheaf.map (homOfLE r).op).hom d) :
    (X.germToFunctionField U).hom a =
      (X.germToFunctionField V).hom b + (X.germToFunctionField W).hom d := by
  have res {Z : X.Opens} [Nonempty Z] (h : T ≤ Z) (z : Γ(X, Z)) :
      (X.germToFunctionField T).hom ((X.presheaf.map (homOfLE h).op).hom z) =
        (X.germToFunctionField Z).hom z :=
    X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) _ z
  rw [← res p a, ← res q b, ← res r d, eq, map_add]

theorem IsDeformationClassMap.cechH1ToH1_germ_eq_of_two_covers
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 (Spec
      (.of R))) c)
    (K : Type u) [Field K] [Algebra R K]
    [IsIntegral (Limits.pullback c (specMap R K))]
    [IsSeparated (pullback.snd c (specMap R K))]
    [SmoothOfRelativeDimension 1 (pullback.snd c (specMap R K))]
    (𝒲 𝒲' : C.TwoAffineOpenCover)
    {δ : RigKerDualNumber c ε K → H1StructureSheaf c K 𝒲}
    {δ' : RigKerDualNumber c ε K → H1StructureSheaf c K 𝒲'}
    (hδ : IsDeformationClassMap c ε K 𝒲 δ) (hδ' : IsDeformationClassMap c ε K 𝒲' δ')
    (x : RigKerDualNumber c ε K)
    (s : ((𝒲.pullback c K).cover (pullback.snd c (specMap R K))).A01)
    (s' : ((𝒲'.pullback c K).cover (pullback.snd c (specMap R K))).A01)
    (hs : δ x = Submodule.Quotient.mk s) (hs' : δ' x = Submodule.Quotient.mk s') :
    let X' : Scheme.{u} := Limits.pullback c (specMap R K)
    let c' : X' ⟶ Spec (.of K) := pullback.snd c (specMap R K)
    let : Algebra K X'.functionField := (AlgebraicCurve.baseToFunctionField c').toAlgebra
    let W : X'.TwoAffineOpenCover := 𝒲.pullback c K
    let W' : X'.TwoAffineOpenCover := 𝒲'.pullback c K
    ∀ [Nonempty (W.U0 ⊓ W.U1 : X'.Opens)] [Nonempty (W'.U0 ⊓ W'.U1 : X'.Opens)]
      (hW : AlgebraicCurve.placesOf c' W.U0 ∪ AlgebraicCurve.placesOf c' W.U1 = Set.univ)
      (hW' : AlgebraicCurve.placesOf c' W'.U0 ∪ AlgebraicCurve.placesOf c' W'.U1 = Set.univ)
      (hsr : (X'.germToFunctionField (W.U0 ⊓ W.U1)).hom s ∈
        AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c' W.U0 ∩ AlgebraicCurve.placesOf c' W.U1)
          (0 : AlgebraicCurve.Divisor K X'.functionField))
      (hsr' : (X'.germToFunctionField (W'.U0 ⊓ W'.U1)).hom s' ∈
        AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c' W'.U0 ∩ AlgebraicCurve.placesOf c'
          W'.U1)
          (0 : AlgebraicCurve.Divisor K X'.functionField)),
      AlgebraicCurve.cechH1ToH1 hW 0
          (Submodule.Quotient.mk ⟨(X'.germToFunctionField (W.U0 ⊓ W.U1)).hom s, hsr⟩) =
        AlgebraicCurve.cechH1ToH1 hW' 0
          (Submodule.Quotient.mk ⟨(X'.germToFunctionField (W'.U0 ⊓ W'.U1)).hom s', hsr'⟩) := by
  intro X' c' alg W W' h h' hW hW' m m'
  obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (W.U0 ⊓ W.U1).isOpen
    (W'.U0 ⊓ W'.U1).isOpen (Set.nonempty_coe_sort.mp h) (Set.nonempty_coe_sort.mp h')
  have : Nonempty (W.U0 ⊓ W'.U0 : X'.Opens) := ⟨⟨z, hz.1.1, hz.2.1⟩⟩
  have : Nonempty (W.U0 ⊓ W'.U1 : X'.Opens) := ⟨⟨z, hz.1.1, hz.2.2⟩⟩
  have : Nonempty (W.U1 ⊓ W'.U0 : X'.Opens) := ⟨⟨z, hz.1.2, hz.2.1⟩⟩
  have : Nonempty (W.U1 ⊓ W'.U1 : X'.Opens) := ⟨⟨z, hz.1.2, hz.2.2⟩⟩
  have : Nonempty ((W.U0 ⊓ W.U1) ⊓ W'.U0 : X'.Opens) := ⟨⟨z, hz.1, hz.2.1⟩⟩
  have : Nonempty ((W.U0 ⊓ W.U1) ⊓ W'.U1 : X'.Opens) := ⟨⟨z, hz.1, hz.2.2⟩⟩
  have : Nonempty (W.U0 ⊓ (W'.U0 ⊓ W'.U1) : X'.Opens) := ⟨⟨z, hz.1.1, hz.2⟩⟩
  obtain ⟨a, b, d, e, left, right, top, _⟩ :=
    IsDeformationClassMap.exists_crossSections c ε K 𝒲 𝒲' hδ hδ' x s s' hs hs'
  exact AlgebraicCurve.cechH1ToH1_mk_eq_cechH1ToH1_mk_of_crossSections hW hW' ⟨_, m⟩ ⟨_, m'⟩
    _ _ _ _
    (AlgebraicCurve.germToFunctionField_inf_mem_lSpaceOn_inter_placesOf c' W.U0 W'.U0 a)
    (AlgebraicCurve.germToFunctionField_inf_mem_lSpaceOn_inter_placesOf c' W.U0 W'.U1 b)
    (AlgebraicCurve.germToFunctionField_inf_mem_lSpaceOn_inter_placesOf c' W.U1 W'.U0 d)
    (AlgebraicCurve.germToFunctionField_inf_mem_lSpaceOn_inter_placesOf c' W.U1 W'.U1 e)
    (germ_sum left) (germ_sum right) (germ_sum top)

end AlgebraicGeometry.RelPicard
