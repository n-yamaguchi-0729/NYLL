/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.GeometricSubgroup

/-!
# The geometric subgroup for an arbitrary Cartesian model

The presentation of the geometric base as a pullback need not be the
chosen limit object. Pass to the canonical pullback by its unique
isomorphism and use functoriality on fundamental groups.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace EtaleCohomology.Families

private theorem path_range_of_surjective {X : Scheme.{u}} [ConnectedSpace X]
    {x y z : GeometricPoint X} (h : z = y)
    {Γ Δ : Type*} [Group Γ] [Group Δ]
    (i : Γ →* EtaleFundamentalGroup X y) (j : Δ →* EtaleFundamentalGroup X z)
    (s : Γ → Δ) (hs : Function.Surjective s) (he : ∀ u, HEq (j (s u)) (i u))
    (H : Subgroup (EtaleFundamentalGroup X x))
    (hj : ∀ t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor z,
      ((etaleFundamentalGroupBasePointHom t).toMonoidHom.comp j).range = H)
    (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor y) :
    ((etaleFundamentalGroupBasePointHom t).toMonoidHom.comp i).range = H := by
  subst z
  refine Eq.trans ?_ (hj t)
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨s u, congrArg (etaleFundamentalGroupBasePointHom t) (eq_of_heq (he u))⟩
  rintro ⟨v, rfl⟩
  obtain ⟨u, rfl⟩ := hs v
  exact ⟨u, congrArg (etaleFundamentalGroupBasePointHom t) (eq_of_heq (he u)).symm⟩

/-- Exactness at an arbitrary arithmetic base point for a Cartesian
presentation of the geometric base over an algebraic closure. -/
theorem geometric_range_eq_ker_of_isPullback (k K : Type u)
    [Field k] [Field K] [Algebra k K] [IsAlgClosure k K]
    {U U₀ : Scheme.{u}} [ConnectedSpace U] [ConnectedSpace U₀]
    [CompactSpace U₀] [QuasiSeparatedSpace U₀]
    (d : U ⟶ U₀) (p : U ⟶ Spec (.of K)) (f : U₀ ⟶ Spec (.of k))
    (sx : IsPullback d p f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (z : GeometricPoint U) (x : GeometricPoint U₀)
    (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor (z.map d)) :
    ((etaleFundamentalGroupBasePointHom t).toMonoidHom.comp
      (etaleFundamentalGroupMap d z).toMonoidHom).range =
    (etaleFundamentalGroupMap f x).toMonoidHom.ker := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let a := sx.isoPullback.hom
  have : UniversalHomeomorphism a := universalHomeomorphism_of_isIso a
  have : ConnectedSpace ↥(pullback f q) := a.surjective.connectedSpace a.continuous
  have ha : a ≫ pullback.fst f q = d := sx.isoPullback_hom_fst
  have hz : (z.map a).map (pullback.fst f q) = z.map d := by
    cases z
    simp only [GeometricPoint.map, Category.assoc, ha]
  exact path_range_of_surjective hz (etaleFundamentalGroupMap d z).toMonoidHom
    (etaleFundamentalGroupMap (pullback.fst f q) (z.map a)).toMonoidHom
    (etaleFundamentalGroupMap a z)
    (etaleFundamentalGroupMap_bijective_of_universalHomeomorphism a z).surjective
    (etaleFundamentalGroupMap_triangle a (pullback.fst f q) d ha z)
    (etaleFundamentalGroupMap f x).toMonoidHom.ker
    (geometric_range_eq_ker k K f x (z.map a)) t

end EtaleCohomology.Families
