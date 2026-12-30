/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Order.DirectedInverseSystem
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFgSubalgebraAbelianSchemePropertyBundlePullback
public import Nyll.AbelianVarieties.Geometry.RelativeGroupLawPullbackCompEqMulEq
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeSchemeHomOverCompMulEqMul
public import Nyll.SchemeTheory.CategoryTheory.Pullback
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackMapIsoUnitPullbackIso
public import Nyll.JacobianVarieties.Picard.Rigidification.SectionModel

/-! # Models of rigidified bundles over finitely generated subalgebras -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

open LFP SectionModel

theorem squarePoint {R B : Type} [CommRing R] [CommRing B]
    {A X : Scheme.{0}} {f : A ⟶ Spec (.of R)} {g : X ⟶ Spec (.of B)}
    (L : RelativeGroupLaw R f) (G : RelativeGroupLaw B g)
    {a : A ⟶ X} {σ : Spec (.of R) ⟶ Spec (.of B)} (h : IsPullback a f g σ)
    (unitEq : (L.one (𝟙 _)).val ≫ a = σ ≫ (G.one (𝟙 _)).val) :
    ((L.prod L).one (𝟙 _)).val ≫ prodMap h h = σ ≫ ((G.prod G).one (𝟙 _)).val := by
  apply pullback.hom_ext <;>
    simp only [RelativeGroupLaw.prod_one, prodPairPt_coe, prodMap, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
        unitEq]

theorem exists_fg_subalgebra_isPullback_prodStr_model
    {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f) :
    ∃ (S₁ : Subalgebra ℤ S) (_ : S₁.FG)
      (A₁ : Scheme.{0}) (f₁ : A₁ ⟶ Spec (CommRingCat.of ↥S₁)) (L₁ : RelativeGroupLaw ↥S₁ f₁)
      (_ : L₁.IsCommutative) (_ : AbelianSchemePropertyBundle ↥S₁ f₁)
      (a : A ⟶ A₁) (ha : IsPullback a f f₁ (Spec.map (CommRingCat.ofHom S₁.val.toRingHom)))
      (_ : ∀ (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of S)) (P Q : SchemeHomOver t f),
        (L.mul t P Q).val ≫ a = (L₁.mul (t ≫ Spec.map (CommRingCat.ofHom S₁.val.toRingHom))
          ⟨P.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, P.property]⟩
          ⟨Q.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, Q.property]⟩).val)
      (M₁ : RigidifiedLineBundle (prodStr f₁ f₁) ((L₁.prod L₁).one (𝟙 (Spec (CommRingCat.of ↥S₁))))
        f₁),
      Nonempty (M.L ≅ (Scheme.Modules.pullback (Cube.aaa S₁.val.toRingHom a ha)).obj M₁.L) := by
  obtain ⟨B, fg, _, X, g, G, a, cart, good, _, _, law⟩ :=
    L.exists_fg_subalgebra_abelianSchemePropertyBundle_isPullback_of_isNoetherianRing
      (A₀ := ℤ) hA ∅
  let i : FGSubalgebra ℤ S := ⟨B, fg⟩
  have : IsProper g := good.proper
  have : QuasiCompact (prodStr (prodStr g g) g) := inferInstance
  have : QuasiSeparated (prodStr (prodStr g g) g) := inferInstance
  have point := squarePoint L G cart
    (Cube.unit G (inclusionAt ℤ S i) L a cart (fun _ t => law t) _
      (by rw [Category.comp_id, Category.id_comp]; rfl))
  have square := cart.pullbackMap_of_baseChange cart
  obtain ⟨j, ij, N, line, rigid, compare⟩ := finiteStage i square cart point M
  let r := transition ℤ S i j ij
  let l := inclusionAt ℤ S j
  obtain ⟨Y, q, H, abelian, p, hp, m, hm, pm, mul, preserves⟩ :=
    L.exists_isPullback_comp_eq_mul_eq_of_isPullback_of_comp_eq (inclusionAt ℤ S i) l r rfl
      X g G good a cart (fun _ t => law t)
  have neutral := squarePoint H G hm
    (Cube.unit G r H m hm preserves _ (by rw [Category.comp_id, Category.id_comp]))
  have lower := hm.pullbackMap_of_baseChange hm
  have upper := hp.pullbackMap_of_baseChange hp
  obtain ⟨D, eq⟩ := ofStage lower hm neutral N line rigid
  refine ⟨j.val, j.property, Y, q, H, abelian.isCommutative H, abelian, p, hp, mul, D, ?_⟩
  have pairs := prodMap_comp cart cart hp hp hm hm pm pm
  have cubes := prodMap_comp square cart upper hp lower hm pairs pm
  let e := (lower.pullbackMap_of_baseChange hm).isoPullback.hom
  obtain ⟨iso⟩ := compare (prodMap upper hp ≫ e)
    ((Category.assoc _ _ _).trans
      ((congrArg (prodMap upper hp ≫ ·)
        (lower.pullbackMap_of_baseChange hm).isoPullback_hom_fst).trans
        cubes))
    ((Category.assoc _ _ _).trans
      ((congrArg (prodMap upper hp ≫ ·)
        (lower.pullbackMap_of_baseChange hm).isoPullback_hom_snd).trans
        (upper.pullbackMap_of_baseChange hp).w))
  rw [eq]
  exact ⟨iso ≪≫ ((Scheme.Modules.pullbackComp (prodMap upper hp) e).app N).symm⟩

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
