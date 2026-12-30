/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.Order.DirectedInverseSystem
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
public import Nyll.AbelianVarieties.Geometry.RelativeGroupLawPullbackCompEqMulEq
public import Nyll.SchemeTheory.CategoryTheory.Pullback
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackMapIsoUnitPullbackIso
public import Nyll.JacobianVarieties.Picard.Rigidification.SectionModel

/-! Descent of rigidified line bundles along affine open covers. -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

open LFP SectionModel

theorem exists_noetherian_descent_affineOpens_of_isPullback_of_isPullback
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f)
    {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation g]
    (M : RigidifiedLineBundle f (L.one (𝟙 (Spec (CommRingCat.of R)))) g) (U : X.affineOpens)
    (S₁ : Subalgebra ℤ R) (hS₁ : S₁.FG)
    (A₁ : Scheme.{0}) (f₁ : A₁ ⟶ Spec (CommRingCat.of ↥S₁)) (L₁ : RelativeGroupLaw ↥S₁ f₁) (hA₁ :
      AbelianSchemePropertyBundle ↥S₁ f₁)
    (a₁ : A ⟶ A₁) (ha₁ : IsPullback a₁ f f₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ R))))
    (hLa₁ : (∀ (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f),
      (L.mul t P Q).val ≫ a₁ = (L₁.mul (t ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥S₁ R)))
        ⟨P.val ≫ a₁, by rw [Category.assoc, ha₁.w, ← Category.assoc, P.property]⟩
        ⟨Q.val ≫ a₁, by rw [Category.assoc, ha₁.w, ← Category.assoc, Q.property]⟩).val))
    (X₁ : Scheme.{0}) (g₁ : X₁ ⟶ Spec (CommRingCat.of ↥S₁)) [LocallyOfFiniteType g₁] [QuasiCompact
      g₁] [QuasiSeparated g₁]
    (u₁ : ((U : X.Opens) : Scheme.{0}) ⟶ X₁)
    (hu₁ : IsPullback u₁ ((U : X.Opens).ι ≫ g) g₁ (Spec.map (CommRingCat.ofHom (algebraMap ↥S₁
      R)))) :
    ∃ (R₀ : Type) (_ : CommRing R₀) (_ : IsNoetherianRing R₀) (φ : R₀ →+* R)
        (A₀ : Scheme.{0}) (f₀ : A₀ ⟶ Spec (CommRingCat.of R₀)) (L₀ : RelativeGroupLaw R₀ f₀) (_ :
          AbelianSchemePropertyBundle R₀ f₀)
        (X₀ : Scheme.{0}) (g₀ : X₀ ⟶ Spec (CommRingCat.of R₀)) (_ : LocallyOfFiniteType g₀)
        (M₀ : RigidifiedLineBundle f₀ (L₀.one (𝟙 (Spec (CommRingCat.of R₀)))) g₀)
        (a : A ⟶ A₀) (ha : IsPullback a f f₀ (Spec.map (CommRingCat.ofHom φ)))
        (u : ((U : X.Opens) : Scheme.{0}) ⟶ X₀) (hu : IsPullback u ((U : X.Opens).ι ≫ g) g₀
          (Spec.map (CommRingCat.ofHom φ))),
        (∀ (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f),
          (L.mul t P Q).val ≫ a = (L₀.mul (t ≫ Spec.map (CommRingCat.ofHom φ))
            ⟨P.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, P.property]⟩
            ⟨Q.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, Q.property]⟩).val) ∧
        Nonempty ((M.pullbackAlong (⟨(U : X.Opens).ι, rfl⟩ : SchemeHomOver ((U : X.Opens).ι ≫ g)
          g)).L ≅
          (Scheme.Modules.pullback
            (pullback.map f ((U : X.Opens).ι ≫ g) f₀ g₀ a u (Spec.map (CommRingCat.ofHom φ))
              ha.w.symm hu.w.symm)).obj M₀.L) := by
  have : IsProper f₁ := hA₁.proper
  have : QuasiCompact (prodStr f₁ g₁) := inferInstance
  have : QuasiSeparated (prodStr f₁ g₁) := inferInstance
  let i : FGSubalgebra ℤ R := ⟨S₁, hS₁⟩
  let t := U.val.ι ≫ g
  let D := M.pullbackAlong (⟨U.val.ι, rfl⟩ : SchemeHomOver t g)
  let σ := Spec.map (CommRingCat.ofHom (inclusionAt ℤ R i))
  have one : (L.one (𝟙 _)).val ≫ a₁ = σ ≫ (L₁.one (𝟙 _)).val :=
    Cube.unit L₁ (inclusionAt ℤ R i) L a₁ ha₁ hLa₁ σ
      (by rw [Category.comp_id, Category.id_comp])
  obtain ⟨j, ij, N, line, along, compare⟩ := finiteStage i ha₁ hu₁ one D
  let r := transition ℤ R i j ij
  let b := Spec.map (CommRingCat.ofHom r)
  let l := inclusionAt ℤ R j
  let τ := Spec.map (CommRingCat.ofHom l)
  have : Algebra.FiniteType ℤ ↥j.val := (Subalgebra.fg_iff_finiteType _).mp j.property
  have : IsNoetherianRing ↥j.val := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨B, d, G, abelian, p, hp, m, hm, pm, mult, preserves⟩ :=
    L.exists_isPullback_comp_eq_mul_eq_of_isPullback_of_comp_eq (inclusionAt ℤ R i) l r rfl
      A₁ f₁ L₁ hA₁ a₁ ha₁ hLa₁
  have unitMap : (G.one (𝟙 _)).val ≫ m = b ≫ (L₁.one (𝟙 _)).val :=
    Cube.unit L₁ r G m hm preserves b (by rw [Category.comp_id, Category.id_comp])
  have hn := IsPullback.of_hasPullback g₁ b
  obtain ⟨E, eq⟩ := ofStage hm hn unitMap N line along
  have factor : τ ≫ b = σ := by
    dsimp only [τ, b, σ]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let q := hn.lift u₁ (t ≫ τ) (by rw [Category.assoc, factor]; exact hu₁.w)
  have qn : q ≫ pullback.fst g₁ b = u₁ := hn.lift_fst _ _ _
  have hq : IsPullback q t (pullback.snd g₁ b) τ := by
    refine IsPullback.of_right ?_ (show q ≫ pullback.snd g₁ b = t ≫ τ from hn.lift_snd _ _ _) hn
    rw [qn, factor]
    exact hu₁
  refine ⟨↥j.val, inferInstance, inferInstance, l, B, d, G, abelian, _, pullback.snd g₁ b,
    inferInstance, E, p, hp, q, hq, mult, ?_⟩
  let e := (hm.pullbackMap_of_baseChange hn).isoPullback.hom
  obtain ⟨iso⟩ := compare (prodMap hp hq ≫ e)
    (by
      rw [Category.assoc, show e ≫ _ = _ from (hm.pullbackMap_of_baseChange hn).isoPullback_hom_fst]
      exact prodMap_comp ha₁ hu₁ hp hq hm hn pm qn)
    (by
      rw [Category.assoc, show e ≫ _ = _ from (hm.pullbackMap_of_baseChange hn).isoPullback_hom_snd]
      exact (hp.pullbackMap_of_baseChange hq).w)
  rw [eq]
  exact ⟨iso ≪≫ ((Scheme.Modules.pullbackComp (prodMap hp hq) e).app N).symm⟩

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
