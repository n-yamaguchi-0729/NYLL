/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Choose
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.RingTheory.Localization.NormTrace
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Nyll.SchemeTheory.RingTheory.NormIdentities
public import Nyll.SchemeTheory.FunctionFields.SectionRanges
import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
import Nyll.SchemeTheory.RingTheory.GenericFiber.Finite
import StacksFrontier.AlgebraicGeometry.FunctionField.SectionsIntersectionStalks
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens

/-! # Norms of regular sections

A section is determined by its generic value. Regularity of the field norm
is tested one stalk at a time, using integral closedness on an affine
neighbourhood. Scalar extension is computed on any pair of nonempty
affine charts using the pushout of their coordinate rings.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace RegularNorm

variable {X Y X' Y' : Scheme.{u}}

private theorem test [IsIntegral Y] (U : Y.Opens) {a b : Γ(Y, U)}
    (eq : ∀ [Nonempty U], Y.germToFunctionField U a = Y.germToFunctionField U b) :
    a = b := by
  apply TopCat.Presheaf.section_ext Y.sheaf U a b
  intro y hy
  let : Nonempty U := ⟨⟨y, hy⟩⟩
  exact congrArg (Y.presheaf.germ U y hy) (Y.germToFunctionField_injective U eq)

private theorem generic [IsIntegral Y] (U : Y.Opens) [h : Nonempty U] :
    genericPoint Y ∈ U := by
  obtain ⟨y⟩ := h
  exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr ⟨y.val, trivial, y.property⟩

private theorem restriction_germ [IsIntegral Y] {U V : Y.Opens} [Nonempty U] [Nonempty V]
    (i : V ⟶ U) (a : Γ(Y, U)) :
    Y.germToFunctionField V (Y.presheaf.map i.op a) = Y.germToFunctionField U a :=
  Y.presheaf.germ_res_apply i _ (generic V) a

private theorem back {U : Y.Opens} {V : X.Opens} [h : Nonempty V]
    (f : X ⟶ Y) (i : V ≤ f ⁻¹ᵁ U) : Nonempty U := by
  obtain ⟨x⟩ := h
  exact ⟨⟨f x.val, i x.property⟩⟩

private theorem dominant [IsIntegral Y] [IsIntegral X] (g : X ⟶ Y) [Flat g] :
    DenseRange g := by
  rw [denseRange_iff_closure_range, ← Set.univ_subset_iff, ← genericPoint_closure Y]
  apply closure_mono
  obtain ⟨x, _, hx⟩ := Flat.generalizingMap g
    ((genericPoint_spec Y).specializes (Set.mem_univ (g (genericPoint X))))
  exact Set.singleton_subset_iff.mpr ⟨x, hx⟩

private theorem chart_nonempty (f : X ⟶ Y) [Surjective f] (V : Y.Opens) [hv : Nonempty V] :
    Nonempty (f ⁻¹ᵁ V) := by
  obtain ⟨⟨y, hy⟩⟩ := hv
  obtain ⟨x, rfl⟩ := f.surjective y
  exact ⟨⟨x, hy⟩⟩

private theorem field_app [IsIntegral Y] [IsIntegral X] (g : X ⟶ Y)
    (d : DenseRange g) (U : Y.Opens) (V : X.Opens) [Nonempty U] [Nonempty V]
    (h : V ≤ g ⁻¹ᵁ U) (s : Γ(Y, U)) :
    g.denseFieldMap d (Y.germToFunctionField U s) =
      X.germToFunctionField V (g.appLE U V h s) := by
  let : Nonempty (g ⁻¹ᵁ U) := ⟨⟨_, h (generic V)⟩⟩
  exact (DFunLike.congr_fun (g.functionFieldMap_comp_germToFunctionField d U) s).trans
    (restriction_germ (homOfLE h) (g.app U s)).symm

variable [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [Surjective f]

private def determinant : X.functionField →* Y.functionField :=
  let : Algebra Y.functionField X.functionField :=
    (f.denseFieldMap f.surjective.denseRange).toAlgebra
  Algebra.norm Y.functionField

private theorem faithful (U : Y.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] :
    Function.Injective (f.app U).hom := by
  intro a b eq
  apply Y.germToFunctionField_injective U
  apply (f.denseFieldMap f.surjective.denseRange).injective
  exact (DFunLike.congr_fun (f.functionFieldMap_comp_germToFunctionField
    f.surjective.denseRange U) a).trans ((congrArg (X.germToFunctionField _) eq).trans
      (DFunLike.congr_fun (f.functionFieldMap_comp_germToFunctionField
        f.surjective.denseRange U) b).symm)

private theorem tower (U : Y.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] :
    let : Algebra Y.functionField X.functionField :=
      (f.denseFieldMap f.surjective.denseRange).toAlgebra
    let : Algebra Γ(Y, U) X.functionField := Algebra.compHom X.functionField (f.app U).hom
    IsScalarTower Γ(Y, U) Y.functionField X.functionField := by
  intro algF algU
  exact IsScalarTower.of_algebraMap_eq' (f.functionFieldMap_comp_germToFunctionField
    f.surjective.denseRange U).symm

variable [IsFinite f]

private theorem on_affine (U : Y.Opens) (hu : IsAffineOpen U)
    [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] [IsIntegrallyClosed Γ(Y, U)] (s : Γ(X, f ⁻¹ᵁ U)) :
    ∃ a : Γ(Y, U), Y.germToFunctionField U a =
      determinant f (X.germToFunctionField (f ⁻¹ᵁ U) s) := by
  let : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let : Algebra Y.functionField X.functionField :=
    (f.denseFieldMap f.surjective.denseRange).toAlgebra
  let : Algebra Γ(Y, U) X.functionField := Algebra.compHom X.functionField (f.app U).hom
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, U) Y.functionField X.functionField := tower f U
  have : IsFractionRing Γ(Y, U) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U hu
  have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) :=
    RingHom.finite_algebraMap.mp (IsFinite.finite_app f U hu)
  have : Algebra.IsIntegral Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := Algebra.IsIntegral.of_finite _ _
  obtain ⟨n, spec⟩ := Algebra.exists_monoidHom_algebraMap_eq_norm_of_isIntegrallyClosed
    (A := Γ(Y, U)) (B := Γ(X, f ⁻¹ᵁ U)) Y.functionField X.functionField
  exact ⟨n s, spec s⟩

private def value {P Q : Scheme.{u}} (p : P ⟶ Q) (W : Q.Opens) (s : Γ(P, p ⁻¹ᵁ W)) :
    Γ(Q, W) :=
  Classical.epsilon fun a =>
    ∀ [IsIntegral P] [IsIntegral Q] [Surjective p] [Nonempty W] [Nonempty (p ⁻¹ᵁ W)],
      Q.germToFunctionField W a = determinant p (P.germToFunctionField (p ⁻¹ᵁ W) s)

private theorem regular (normal : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U))
    (W : Y.Opens) [Nonempty W] [Nonempty (f ⁻¹ᵁ W)] (s : Γ(X, f ⁻¹ᵁ W)) :
    Y.germToFunctionField W (value f W s) =
      determinant f (X.germToFunctionField (f ⁻¹ᵁ W) s) := by
  obtain ⟨a, ha⟩ := exists_germToFunctionField_eq_of_forall_mem_range Y W
    (determinant f (X.germToFunctionField (f ⁻¹ᵁ W) s)) fun y => by
      obtain ⟨U, hu, hy, sub⟩ := exists_isAffineOpen_mem_and_subset y.property
      let : Nonempty U := ⟨⟨_, hy⟩⟩
      let : Nonempty (f ⁻¹ᵁ U) := chart_nonempty f U
      have : IsIntegrallyClosed Γ(Y, U) := normal U hu
      let i := homOfLE (f.preimage_mono sub)
      obtain ⟨t, ht⟩ := on_affine f U hu (X.presheaf.map i.op s)
      rw [restriction_germ] at ht
      exact ⟨Y.presheaf.germ U y hy t, (Y.algebraMap_germ_eq_germToFunctionField hy t).trans ht⟩
  have witness : ∃ a : Γ(Y, W),
    ∀ [IsIntegral X] [IsIntegral Y] [Surjective f] [Nonempty W] [Nonempty (f ⁻¹ᵁ W)],
      Y.germToFunctionField W a = determinant f (X.germToFunctionField (f ⁻¹ᵁ W) s) :=
    ⟨a, by intros; exact ha⟩
  exact Classical.epsilon_spec witness


private theorem compare [IsIntegral X'] [IsIntegral Y']
    (g : Y' ⟶ Y) (p : X' ⟶ Y') (j : X' ⟶ X)
    (sq : IsPullback j p f g) [Flat g] [Flat j] [IsFinite p] [Surjective p]
    (U : Y.Opens) (V : Y'.Opens) (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    [Nonempty U] [Nonempty V] [Nonempty (f ⁻¹ᵁ U)]
    (sub : V ≤ g ⁻¹ᵁ U) (s : Γ(X, f ⁻¹ᵁ U)) :
    g.denseFieldMap (dominant g)
        (determinant f (X.germToFunctionField (f ⁻¹ᵁ U) s)) =
      determinant p (j.denseFieldMap (dominant j)
        (X.germToFunctionField (f ⁻¹ᵁ U) s)) := by
  let : Nonempty (p ⁻¹ᵁ V) := chart_nonempty p V
  have incl : p ⁻¹ᵁ V ≤ j ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, sq.w, Scheme.Hom.comp_preimage]
    exact p.preimage_mono sub
  have push := isPushout_appLE_of_isPullback sq hu (hu.preimage f) le_rfl hv sub
    (inf_eq_right.mpr incl).symm
  rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app p] at push
  let : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let : Algebra Γ(Y', V) Γ(X', p ⁻¹ᵁ V) := (p.app V).hom.toAlgebra
  let : Algebra Γ(Y, U) Γ(Y', V) := (g.appLE U V sub).hom.toAlgebra
  let : Algebra Γ(X, f ⁻¹ᵁ U) Γ(X', p ⁻¹ᵁ V) :=
    (j.appLE (f ⁻¹ᵁ U) (p ⁻¹ᵁ V) incl).hom.toAlgebra
  let : Algebra Γ(Y, U) Γ(X', p ⁻¹ᵁ V) :=
    Algebra.compHom Γ(X', p ⁻¹ᵁ V) (g.appLE U V sub).hom
  have : IsScalarTower Γ(Y, U) Γ(Y', V) Γ(X', p ⁻¹ᵁ V) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ(X', p ⁻¹ᵁ V) :=
    IsScalarTower.of_algebraMap_eq fun a => (ConcreteCategory.congr_hom push.w a).symm
  have : Algebra.IsPushout Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ(Y', V) Γ(X', p ⁻¹ᵁ V) :=
    CommRingCat.isPushout_iff_isPushout.mp push
  have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) :=
    RingHom.finite_algebraMap.mp (IsFinite.finite_app f U hu)
  let : Algebra Y.functionField X.functionField :=
    (f.denseFieldMap f.surjective.denseRange).toAlgebra
  let : Algebra Y'.functionField X'.functionField :=
    (p.denseFieldMap p.surjective.denseRange).toAlgebra
  let : Algebra Γ(Y, U) X.functionField := Algebra.compHom X.functionField (f.app U).hom
  let : Algebra Γ(Y', V) X'.functionField := Algebra.compHom X'.functionField (p.app V).hom
  have : IsScalarTower Γ(Y, U) Y.functionField X.functionField := tower f U
  have : IsScalarTower Γ(Y', V) Y'.functionField X'.functionField := tower p V
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y', V) Γ(X', p ⁻¹ᵁ V) X'.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsFractionRing Γ(Y, U) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U hu
  have : IsFractionRing Γ(Y', V) Y'.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y' V hv
  have : IsFractionRing Γ(X, f ⁻¹ᵁ U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X _ (hu.preimage f)
  have : IsFractionRing Γ(X', p ⁻¹ᵁ V) X'.functionField :=
    functionField_isFractionRing_of_isAffineOpen X' _ (hv.preimage p)
  rw [field_app j (dominant j) _ _ incl]
  exact Algebra.norm_algebraMap_eq_of_isPushout_of_isFractionRing
    (A := Γ(Y, U)) (B := Γ(X, f ⁻¹ᵁ U)) (A' := Γ(Y', V)) (B' := Γ(X', p ⁻¹ᵁ V))
    (faithful f U) (faithful p V) Y.functionField X.functionField Y'.functionField X'.functionField
    (g.denseFieldMap (dominant g)) (RingHom.ext (field_app g (dominant g) U V sub)) s

private theorem scalar (U : Y.Opens) (hu : IsAffineOpen U) [Nonempty U]
    [Nonempty (f ⁻¹ᵁ U)] :
    let : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    ∀ [Module.Free Γ(Y, U) Γ(X, f ⁻¹ᵁ U)] [Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U)]
      (s : Γ(X, f ⁻¹ᵁ U)), Y.germToFunctionField U (Algebra.norm Γ(Y, U) s) =
        determinant f (X.germToFunctionField (f ⁻¹ᵁ U) s) := by
  intro alg _ _ s
  let : Algebra Y.functionField X.functionField :=
    (f.denseFieldMap f.surjective.denseRange).toAlgebra
  let : Algebra Γ(Y, U) X.functionField := Algebra.compHom X.functionField (f.app U).hom
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, U) Y.functionField X.functionField := tower f U
  have : IsFractionRing Γ(Y, U) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U hu
  have : IsFractionRing Γ(X, f ⁻¹ᵁ U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X _ (hu.preimage f)
  have : Algebra.IsIntegral Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsAlgebraic Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := Algebra.IsIntegral.isAlgebraic
  have : IsLocalization (Algebra.algebraMapSubmonoid Γ(X, f ⁻¹ᵁ U) (nonZeroDivisors Γ(Y, U)))
      X.functionField := EtaleFundamentalGroups.fractionField_isLocalization_of_algebraic
        Γ(Y, U) Γ(X, f ⁻¹ᵁ U) X.functionField (faithful f U)
  have : Algebra.IsPushout Γ(Y, U) Y.functionField Γ(X, f ⁻¹ᵁ U) X.functionField :=
    (Algebra.isPushout_of_isLocalization (nonZeroDivisors Γ(Y, U)) _ _ _).symm
  exact Algebra.norm_pushout (K := Γ(Y, U)) (D := Y.functionField) (T := X.functionField) s

end RegularNorm

open RegularNorm

theorem Scheme.exists_normSections_mul_map_eq_norm_of_isFinite_of_isIntegrallyClosed :
    ∃ Nf : ∀ ⦃X Y : Scheme.{u}⦄ (π : X ⟶ Y) (W : Y.Opens), Γ(X, π ⁻¹ᵁ W) → Γ(Y, W),
      ∀ ⦃X Y : Scheme.{u}⦄ (π : X ⟶ Y) [IsFinite π] [Surjective π] [IsIntegral X] [IsIntegral Y],
        (∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U)) →
        (∀ W : Y.Opens, Nf π W 1 = 1 ∧ ∀ a b : Γ(X, π ⁻¹ᵁ W), Nf π W (a * b) = Nf π W a * Nf π W
          b) ∧
        (∀ (W W' : Y.Opens) (h : W' ≤ W) (a : Γ(X, π ⁻¹ᵁ W)),
          Nf π W' (X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op a) =
            Y.presheaf.map (homOfLE h).op (Nf π W a)) ∧
        (∀ (W : Y.Opens), IsAffineOpen W →
          let : Algebra Γ(Y, W) Γ(X, π ⁻¹ᵁ W) := (π.app W).hom.toAlgebra
          ∀ [Module.Free Γ(Y, W) Γ(X, π ⁻¹ᵁ W)] [Module.Finite Γ(Y, W) Γ(X, π ⁻¹ᵁ W)],
          ∀ a : Γ(X, π ⁻¹ᵁ W), Nf π W a = Algebra.norm Γ(Y, W) a) ∧
        (∀ ⦃X' Y' : Scheme.{u}⦄ (g : Y' ⟶ Y) (π' : X' ⟶ Y') (g' : X' ⟶ X) (sq : IsPullback g' π' π
          g),
          ∀ [Flat g] [IsIntegral X'] [IsIntegral Y'],
          (∀ U : Y'.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y', U)) →
          ∀ (W : Y.Opens) (a : Γ(X, π ⁻¹ᵁ W)),
            Nf π' (g ⁻¹ᵁ W) (X'.presheaf.map (eqToHom (show π' ⁻¹ᵁ (g ⁻¹ᵁ W) = g' ⁻¹ᵁ (π ⁻¹ᵁ W) by
                rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq.w])).op
              ((g'.app (π ⁻¹ᵁ W)).hom a)) =
            (g.app W).hom (Nf π W a)) := by
  refine ⟨fun {_ _} f W s => value f W s, ?_⟩
  intro X Y f _ _ _ _ normal
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W
    constructor
    · apply test
      intro _
      let : Nonempty (f ⁻¹ᵁ W) := chart_nonempty f W
      rw [regular f normal, map_one, map_one, map_one]
    · intro a b
      apply test
      intro _
      let : Nonempty (f ⁻¹ᵁ W) := chart_nonempty f W
      rw [map_mul, regular f normal, map_mul, map_mul, regular f normal, regular f normal]
  · intro U V i s
    apply test
    intro _
    let : Nonempty U := ⟨⟨_, i (generic V)⟩⟩
    let : Nonempty (f ⁻¹ᵁ U) := chart_nonempty f U
    let : Nonempty (f ⁻¹ᵁ V) := chart_nonempty f V
    rw [restriction_germ, regular f normal, regular f normal, restriction_germ]
  · intro U hu alg _ _ s
    apply test
    intro _
    let : Nonempty (f ⁻¹ᵁ U) := chart_nonempty f U
    rw [regular f normal, scalar f U hu]
  · intro X' Y' g p j sq _ _ _ normal' W s
    apply test
    intro _
    have : IsFinite p := MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
    have : Surjective p := MorphismProperty.of_isPullback (P := @Surjective) sq inferInstance
    have : Flat j := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    let : Nonempty W := back (U := W) (V := g ⁻¹ᵁ W) g le_rfl
    let : Nonempty (f ⁻¹ᵁ W) := chart_nonempty f W
    let : Nonempty (p ⁻¹ᵁ (g ⁻¹ᵁ W)) := chart_nonempty p _
    let : Nonempty (j ⁻¹ᵁ (f ⁻¹ᵁ W)) := by
      rw [← Scheme.Hom.comp_preimage, sq.w, Scheme.Hom.comp_preimage]
      exact chart_nonempty p _
    have nat (Z : Y.Opens) [Nonempty Z] [Nonempty (g ⁻¹ᵁ Z)] (a : Γ(Y, Z)) :
        Y'.germToFunctionField _ (g.app Z a) =
          g.denseFieldMap (dominant g) (Y.germToFunctionField _ a) :=
      (DFunLike.congr_fun (g.functionFieldMap_comp_germToFunctionField (dominant g) Z) a).symm
    rw [regular p normal', restriction_germ, nat, regular f normal]
    have pull := DFunLike.congr_fun (j.functionFieldMap_comp_germToFunctionField
      (dominant j) (f ⁻¹ᵁ W)) s
    change j.denseFieldMap (dominant j) (X.germToFunctionField _ s) =
      X'.germToFunctionField _ (j.app _ s) at pull
    rw [← pull]
    obtain ⟨U, hu, η, i⟩ := exists_isAffineOpen_mem_and_subset (generic W)
    let : Nonempty U := ⟨⟨_, η⟩⟩
    let : Nonempty (f ⁻¹ᵁ U) := chart_nonempty f U
    have hη : genericPoint Y' ∈ g ⁻¹ᵁ U := by
      change g (genericPoint Y') ∈ U
      rwa [g.map_genericPoint_of_denseRange (dominant g)]
    obtain ⟨V, hv, η', sub⟩ := exists_isAffineOpen_mem_and_subset hη
    let : Nonempty V := ⟨⟨_, η'⟩⟩
    rw [← restriction_germ (homOfLE (f.preimage_mono i)) s]
    exact (RegularNorm.compare f g p j sq U V hu hv sub _).symm

end AlgebraicGeometry

end
