/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Nyll.SchemeTheory.Modules.Differentials.TopFormMaps
public import Nyll.AbelianVarieties.Geometry.InvariantDifferentials
public import Nyll.SchemeTheory.RingTheory.Differentials.TopForms
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.KaehlerDifferentials
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections

/-! # Evaluating an invariant top form on a translated field point -/

@[expose] public section

attribute [local instance] AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra Opposite
open SchemeTheory.TopFormMaps.AffineCharts
open AbelianVarieties.NOSProofs.InvariantTopForms
open TranslationForms (mulMap mulMap_comp comp_mulMap_eq)
open TopFormOrder (topFormMap topFormMap_topFormMap)

namespace GoodReductionJacobian.RelativeGroupLaw

/-- A chart containing a point of a scheme over a field gives a compatible
tower of scalars from the field to the point. -/
private theorem affinePointTower {K L : Type u} [Field K] [Field L] [Algebra K L]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of K)) {U : X.Opens} (hu : IsAffineOpen U)
    [Algebra Γ(X, U) L]
    (over : (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) L)) ≫ hu.fromSpec) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    let _ := g.sectionsAlgebra U
    IsScalarTower K Γ(X, U) L := by
  intro scalars
  apply IsScalarTower.of_algebraMap_eq'
  have triangle := IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top _) hu
    (le_top : U ≤ g ⁻¹ᵁ ⊤)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at triangle
  have ringEq : CommRingCat.ofHom (algebraMap K L) =
      CommRingCat.ofHom ((algebraMap Γ(X, U) L).comp (algebraMap K Γ(X, U))) := by
    apply Spec.map_injective
    rw [← over, Category.assoc, ← triangle, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  exact congrArg CommRingCat.Hom.hom ringEq

/-- Evaluating a regular function after restriction along a morphism agrees
with evaluating it at the image point. -/
private theorem evaluateChart {F : Type u} [Field F] {X Y : Scheme.{u}} (f : X ⟶ Y)
    {W : X.Opens} {U : Y.Opens} (hw : IsAffineOpen W) (hu : IsAffineOpen U)
    (le : W ≤ f ⁻¹ᵁ U) [Algebra Γ(X, W) F] [Algebra Γ(Y, U) F]
    (eq : (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W) F)) ≫ hw.fromSpec) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) F)) ≫ hu.fromSpec) :
    let _ := (f.appLE U W le).hom.toAlgebra
    IsScalarTower Γ(Y, U) Γ(X, W) F := by
  intro scalars
  apply IsScalarTower.of_algebraMap_eq'
  apply ringHom_eq_of_specMap_comp_fromSpec hu
  change _ = Spec.map (CommRingCat.ofHom
    ((algebraMap Γ(X, W) F).comp (f.appLE U W le).hom)) ≫ _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
    IsAffineOpen.SpecMap_appLE_fromSpec _ hu hw le, ← Category.assoc]
  exact eq.symm

private theorem pointMemChart {F : Type u} [Field F] {X : Scheme.{u}} {U : X.Opens}
    (hu : IsAffineOpen U) [Algebra Γ(X, U) F] {z : Spec (.of F) ⟶ X}
    (eq : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) F)) ≫ hu.fromSpec = z) :
    z.base (IsLocalRing.closedPoint F) ∈ U := by
  rw [← eq, ← SetLike.mem_coe, ← hu.range_fromSpec]
  exact ⟨_, rfl⟩

theorem topFormMap_mul_eq_of_forall_topFormMap_appLE_mul_eq
    {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K))
    [Smooth g] (LG : RelativeGroupLaw K g) (d : ℕ) [SmoothOfRelativeDimension d g]
    (ω : Γ(g.topDifferentials d, ⊤))
    (hω : ∀ (V U' U'' : G.Opens) (_ : IsAffineOpen V) (_ : IsAffineOpen U')
        (_ : IsAffineOpen U'') (W : (pullback g g).Opens) (_ : IsAffineOpen W)
        (hWV : W ≤ pullback.fst g g ⁻¹ᵁ V) (hWU' : W ≤ pullback.snd g g ⁻¹ᵁ U')
        (hWU'' : W ≤ (LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
            ⟨pullback.snd g g, pullback.condition.symm⟩).val ⁻¹ᵁ U''),
        let _ : Algebra K Γ(G, V) := g.sectionsAlgebra V
        let _ : Algebra K Γ(G, U') := g.sectionsAlgebra U'
        let _ : Algebra K Γ(G, U'') := g.sectionsAlgebra U''
        let _ : Algebra K Γ(pullback g g, W) := (pullback.fst g g ≫ g).sectionsAlgebra W
        let : Algebra Γ(G, V) Γ(pullback g g, W) := ((pullback.fst g g).appLE V W hWV).hom.toAlgebra
        let : Algebra Γ(G, U') Γ(pullback g g, W) := ((pullback.snd g g).appLE U' W
          hWU').hom.toAlgebra
        let : Algebra Γ(G, U'') Γ(pullback g g, W) :=
          ((LG.mul (pullback.fst g g ≫ g) ⟨pullback.fst g g, rfl⟩
            ⟨pullback.snd g g, pullback.condition.symm⟩).val.appLE U'' W hWU'').hom.toAlgebra
        ∀ [IsScalarTower K Γ(G, V) Γ(pullback g g, W)] [IsScalarTower K Γ(G, U') Γ(pullback g g, W)]
          [IsScalarTower K Γ(G, U'') Γ(pullback g g, W)],
        ∀ (ω' : ⋀[Γ(G, U')]^d (g.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(G, U'')]^d (g.kaehlerPresheaf.obj (op U''))),
          g.topToSections d U' ω' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          g.topToSections d U'' ω'' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K Γ(G, V) Γ(G, U'') Γ(pullback g g, W) d ω'' =
            TopFormOrder.topFormMap K Γ(G, V) Γ(G, U') Γ(pullback g g, W) d ω') :
    ∀ (L F : Type u) [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra K F] [IsScalarTower K
      L F]
        (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) g)
        (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K F))) g)
        (U' U'' : G.Opens) (hU' : IsAffineOpen U') (hU'' : IsAffineOpen U'')
        [Algebra Γ(G, U') F] [Algebra Γ(G, U'') F],
        let _ : Algebra K Γ(G, U') := g.sectionsAlgebra U'
        let _ : Algebra K Γ(G, U'') := g.sectionsAlgebra U''
        ∀ [IsScalarTower K Γ(G, U') F] [IsScalarTower K Γ(G, U'') F],
        Spec.map (CommRingCat.ofHom (algebraMap Γ(G, U') F)) ≫ hU'.fromSpec = x.val →
        Spec.map (CommRingCat.ofHom (algebraMap Γ(G, U'') F)) ≫ hU''.fromSpec =
          (LG.mul (Spec.map (CommRingCat.ofHom (algebraMap K F)))
            ⟨Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.val, by
              rw [Category.assoc, a.property, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← IsScalarTower.algebraMap_eq]⟩ x).val →
        ∀ (ω' : ⋀[Γ(G, U')]^d (g.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(G, U'')]^d (g.kaehlerPresheaf.obj (op U''))),
          g.topToSections d U' ω' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          g.topToSections d U'' ω'' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K L Γ(G, U'') F d ω'' = TopFormOrder.topFormMap K L Γ(G, U') F d
            ω' := by
  intro L F _ _ _ _ _ _ a x U' U'' hu hv _ _ _ _ _ _ point translated η ξ hη hξ
  let t := Spec.map (CommRingCat.ofHom (algebraMap K F))
  let shift : SchemeHomOver t g :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.val, by
      rw [Category.assoc, a.property, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq]⟩
  let pair := pullback.lift shift.val x.val (shift.property.trans x.property.symm)
  have first : pair ≫ pullback.fst g g = shift.val := pullback.lift_fst _ _ _
  have second : pair ≫ pullback.snd g g = x.val := pullback.lift_snd _ _ _
  have product := comp_mulMap_eq g LG t pair shift x first second
  obtain ⟨V, affine, mem, _⟩ := exists_isAffineOpen_mem_and_subset
    (show a.val.base (IsLocalRing.closedPoint L) ∈ (⊤ : G.Opens) from trivial)
  obtain ⟨r, atV⟩ := exists_ringHom_of_mem affine a.val mem
  let _ := g.sectionsAlgebra V
  let _ := r.toAlgebra
  let _ := ((algebraMap L F).comp r).toAlgebra
  have : IsScalarTower K Γ(G, V) L := affinePointTower (L := L) g affine
    ((congrArg (· ≫ g) atV).trans a.property)
  have : IsScalarTower Γ(G, V) L F := IsScalarTower.of_algebraMap_eq' rfl
  have atShift : Spec.map (CommRingCat.ofHom (algebraMap Γ(G, V) F)) ≫ affine.fromSpec =
      shift.val := by
    change Spec.map (CommRingCat.ofHom ((algebraMap L F).comp r)) ≫ _ = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, atV]
  let O := pullback.fst g g ⁻¹ᵁ V ⊓ (pullback.snd g g ⁻¹ᵁ U' ⊓ mulMap g LG ⁻¹ᵁ U'')
  have lands : pair.base (IsLocalRing.closedPoint F) ∈ O := by
    refine ⟨?_, ?_, ?_⟩
    · exact pointMemChart affine (atShift.trans first.symm)
    · exact pointMemChart hu (point.trans second.symm)
    · exact pointMemChart hv (translated.trans product.symm)
  obtain ⟨W, hw, memW, small⟩ := exists_isAffineOpen_mem_and_subset lands
  obtain ⟨s, atW⟩ := exists_ringHom_of_mem hw pair memW
  have v : W ≤ pullback.fst g g ⁻¹ᵁ V := small.trans inf_le_left
  have u : W ≤ pullback.snd g g ⁻¹ᵁ U' := small.trans (inf_le_right.trans inf_le_left)
  have w : W ≤ mulMap g LG ⁻¹ᵁ U'' := small.trans (inf_le_right.trans inf_le_right)
  let _ := (pullback.fst g g ≫ g).sectionsAlgebra W
  let _ := s.toAlgebra
  let _ := ((pullback.fst g g).appLE V W v).hom.toAlgebra
  let _ := ((pullback.snd g g).appLE U' W u).hom.toAlgebra
  let _ := ((mulMap g LG).appLE U'' W w).hom.toAlgebra
  have : IsScalarTower K Γ(G, V) Γ(pullback g g, W) :=
    SectionTowers.of_comp_eq (pullback.fst g g) g (pullback.fst g g ≫ g) rfl V W v
  have towerLeft : IsScalarTower K Γ(G, U') Γ(pullback g g, W) :=
    SectionTowers.of_comp_eq (pullback.snd g g) g (pullback.fst g g ≫ g) pullback.condition.symm
      U' W u
  have towerRight : IsScalarTower K Γ(G, U'') Γ(pullback g g, W) :=
    SectionTowers.of_comp_eq (mulMap g LG) g (pullback.fst g g ≫ g) (mulMap_comp g LG) U'' W w
  have : IsScalarTower Γ(G, V) Γ(pullback g g, W) F :=
    evaluateChart (F := F) (pullback.fst g g) hw affine v
      ((congrArg (· ≫ pullback.fst g g) atW).trans (first.trans atShift.symm))
  have : IsScalarTower Γ(G, U') Γ(pullback g g, W) F :=
    evaluateChart (F := F) (pullback.snd g g) hw hu u
      ((congrArg (· ≫ pullback.snd g g) atW).trans (second.trans point.symm))
  have : IsScalarTower Γ(G, U'') Γ(pullback g g, W) F :=
    evaluateChart (F := F) (mulMap g LG) hw hv w
      ((congrArg (· ≫ mulMap g LG) atW).trans (product.trans translated.symm))
  have chart := hω V U' U'' affine hu hv W hw v u w η ξ hη hξ
  have specialized := congrArg (topFormMap Γ(G, V) L Γ(pullback g g, W) F d) chart
  exact (@topFormMap_topFormMap K Γ(G, V) L Γ(G, U'') Γ(pullback g g, W) F
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ towerRight _ _ _ _ _ _ _ d ξ).symm.trans
    (specialized.trans (@topFormMap_topFormMap K Γ(G, V) L Γ(G, U') Γ(pullback g g, W) F
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ towerLeft _ _ _ _ _ _ _ d η))

theorem exists_isFrameOn_topDifferentials_forall_topFormMap_mul_eq
    {K : Type u} [Field K] {G : Scheme.{u}} (g : G ⟶ Spec (CommRingCat.of K))
    [Smooth g] (LG : RelativeGroupLaw K g) (d : ℕ) [SmoothOfRelativeDimension d g] :
    ∃ ω : Γ(g.topDifferentials d, ⊤), Scheme.Modules.IsFrameOn ω ⊤ ∧
      ∀ (L F : Type u) [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra K F] [IsScalarTower
        K L F]
        (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) g)
        (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K F))) g)
        (U' U'' : G.Opens) (hU' : IsAffineOpen U') (hU'' : IsAffineOpen U'')
        [Algebra Γ(G, U') F] [Algebra Γ(G, U'') F],
        let _ : Algebra K Γ(G, U') := g.sectionsAlgebra U'
        let _ : Algebra K Γ(G, U'') := g.sectionsAlgebra U''
        ∀ [IsScalarTower K Γ(G, U') F] [IsScalarTower K Γ(G, U'') F],
        Spec.map (CommRingCat.ofHom (algebraMap Γ(G, U') F)) ≫ hU'.fromSpec = x.val →
        Spec.map (CommRingCat.ofHom (algebraMap Γ(G, U'') F)) ≫ hU''.fromSpec =
          (LG.mul (Spec.map (CommRingCat.ofHom (algebraMap K F)))
            ⟨Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.val, by
              rw [Category.assoc, a.property, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← IsScalarTower.algebraMap_eq]⟩ x).val →
        ∀ (ω' : ⋀[Γ(G, U')]^d (g.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(G, U'')]^d (g.kaehlerPresheaf.obj (op U''))),
          g.topToSections d U' ω' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          g.topToSections d U'' ω'' = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K L Γ(G, U'') F d ω'' = TopFormOrder.topFormMap K L Γ(G, U') F d
            ω' := by
  refine Exists.imp ?_ (exists_isFrameOn_topDifferentials_forall_topFormMap_appLE_mul_eq g LG d)
  exact fun ω data => ⟨data.1, topFormMap_mul_eq_of_forall_topFormMap_appLE_mul_eq g LG d ω data.2⟩

end GoodReductionJacobian.RelativeGroupLaw
