/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.RestrictionExact
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Geometric points and stalks

A geometric point is specified by a level and a morphism from the spectrum
of a separably closed field. Its stalk functor is restriction to the level
followed by the ordinary étale stalk. We show directly that stalks determine
morphisms, allowing coefficients in a larger universe than the geometric
points. See Friedlander, Proposition 2.2.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits Opposite

variable {S : Scheme.{u}} {X : SimplicialObject Scheme.{u}}

/-- Maps of abelian sheaves on the ordinary étale site are determined
by their action on all geometric stalks. -/
theorem smallEtale_stalk_hom_ext {F G : Sheaf S.smallEtaleTopology Ab.{u + 1}}
    {f g : F ⟶ G}
    (h : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S),
      (Scheme.pointSmallEtale s).sheafFiber.map f = (Scheme.pointSmallEtale s).sheafFiber.map g) :
    f = g := by
  have : PreservesFilteredColimitsOfSize.{u, u} (forget Ab.{u + 1}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1} (forget Ab.{u + 1})
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro z
  let x := f.hom.app U z
  let y := g.hom.app U z
  let R : Sieve U.unop := Presheaf.equalizerSieve (F := G.obj) (X := U) x y
  have hR : R ∈ S.smallEtaleTopology U.unop := by
    rw [mem_smallEtaleTopology_iff]
    intro p
    let L := SeparableClosure (U.unop.left.residueField p)
    let a := (Scheme.SpecToEquivOfField L U.unop.left).symm
      ⟨p, CommRingCat.ofHom (algebraMap (U.unop.left.residueField p) L)⟩
    let s := a ≫ U.unop.hom
    let Φ := Scheme.pointSmallEtale s
    let t : Φ.fiber.obj U.unop := Over.homMk a rfl
    have he : Φ.toPresheafFiber U.unop t G.obj x = Φ.toPresheafFiber U.unop t G.obj y := by
      refine (Φ.toPresheafFiber_naturality_apply f.hom U.unop t z).symm.trans ?_
      refine Eq.trans ?_ (Φ.toPresheafFiber_naturality_apply g.hom U.unop t z)
      exact ConcreteCategory.congr_hom (h L s) _
    obtain ⟨V, e, v, hv, hv'⟩ := (Φ.toPresheafFiber_eq_iff' (P := G.obj) U.unop t x y).mp he
    refine ⟨V, e, hv', v.left (default : Spec (.of L)), ?_⟩
    have hw : v.left ≫ e.left = a := congrArg Over.Hom.left hv
    refine Eq.trans (congrArg (fun k : Spec (.of L) ⟶ U.unop.left ↦ k default) hw) ?_
    dsimp only [a]
    rw [Scheme.SpecToEquivOfField_symm_apply, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  have hsep := ((isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose S.smallEtaleTopology (forget Ab.{u + 1})).obj G).property).isSeparated
  exact (hsep R hR).ext (fun _ _ hf ↦ hf)

/-- A geometric point of a simplicial scheme has a specified degree. -/
structure GeometricPoint (X : SimplicialObject Scheme.{u}) where
  /-- Degree containing the point. -/
  level : SimplexCategoryᵒᵖ
  /-- Field defining the point. -/
  Ω : Type u
  /-- The scalar field structure. -/
  [field : Field Ω]
  /-- Geometric points have separably closed fields of definition. -/
  [sep : IsSepClosed Ω]
  /-- The chosen point of this level. -/
  hom : Spec (.of Ω) ⟶ X.obj level

attribute [instance] GeometricPoint.field GeometricPoint.sep

/-- The stalk at a geometric point, formed in the ordinary small étale
site of its level. -/
noncomputable abbrev GeometricPoint.stalk (a : GeometricPoint X) :
    Sheaf (etaleTopology X) Ab.{u + 1} ⥤ Ab.{u + 1} :=
  restrictSheaf X a.level Ab ⋙ (Scheme.pointSmallEtale a.hom).sheafFiber

/-- Geometric stalks jointly detect equality of maps of abelian sheaves. -/
theorem hom_ext_of_stalk {F G : Sheaf (etaleTopology X) Ab.{u + 1}}
    {f g : F ⟶ G} (h : ∀ a : GeometricPoint X, a.stalk.map f = a.stalk.map g) : f = g := by
  apply hom_ext_of_restrict
  intro n
  apply smallEtale_stalk_hom_ext
  intro K _ _ s
  exact h ⟨n, K, s⟩

end EtaleHomotopy
