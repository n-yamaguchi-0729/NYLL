/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Equivalence
public import Nyll.EtaleHomotopy.Pro.Completion.Pointed
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Pro
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Realized homotopy groups of pointed simplicial sets

Use the marked point in geometric realization as base point in the
cubical homotopy groups. A weak equivalence in the pointed localization
induces an isomorphism by free homotopy invariance.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial SSet Topology

universe u w t

namespace EtaleHomotopy

namespace Higher

/-- The point in geometric realization determined by the marking. -/
def point (X : PointedSSet.{u}) : |X.right| :=
  SSet.toTop.map X.hom default

/-- Realization of a pointed morphism preserves the marked point. -/
theorem map_point {X Y : PointedSSet.{u}} (f : X ⟶ Y) :
    SSet.toTop.map f.right (point X) = point Y := by
  have h := SSet.toTop.map_comp X.hom f.right
  rw [Under.w f] at h
  exact congrArg (fun k : |(Δ[0] : SSet.{u})| ⟶ |Y.right| ↦ k default) h.symm

/-- Equal continuous maps induce equal based homomorphisms. -/
theorem map_congr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (N : Type) [Nonempty N] [DecidableEq N]
    {f g : C(X, Y)} {h : f x = y} {k : g x = y} (e : f = g) :
    map N f h = map N g k := by
  subst f
  rfl

end Higher

variable (n : ℕ) [NeZero n]

/-- The positive homotopy groups of a pointed simplicial set, computed on its realization. -/
def realizedπ : PointedSSet.{u} ⥤ GrpCat.{u} where
  obj X := GrpCat.of (π_ n |X.right| (Higher.point X))
  map f := GrpCat.ofHom (Higher.map (Fin n) (SSet.toTop.map f.right).hom (Higher.map_point f))
  map_id X := by
    apply GrpCat.hom_ext
    refine Eq.trans ?_ (Higher.map_id (Fin n) (Higher.point X))
    exact Higher.map_congr _ (congrArg TopCat.Hom.hom (SSet.toTop.map_id X.right))
  map_comp {X Y Z} f g := by
    apply GrpCat.hom_ext
    refine Eq.trans ?_ (Higher.map_comp (Fin n) _ (Higher.map_point f) _ (Higher.map_point g))
    exact Higher.map_congr _ (congrArg TopCat.Hom.hom (SSet.toTop.map_comp f.right g.right))

/-- The realized homotopy group functor inverts weak equivalences. -/
theorem realizedπ_inverts : pointedWeakEquivalences.{u}.IsInvertedBy (realizedπ n) := by
  intro X Y f hf
  obtain ⟨e, he⟩ := hf
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (Higher.bijective_map_of_equivalence (Fin n) _ (Higher.map_point f) e he)

/-- Homotopy groups in positive dimension on the pointed homotopy category. -/
def homotopyπ : HoPointedSSet.{u} ⥤ GrpCat.{u} :=
  Localization.lift _ (realizedπ_inverts n) pointedHomotopyType

/-- Localization recovers the realized group functor. -/
def homotopyπIso : pointedHomotopyType.{u} ⋙ homotopyπ n ≅ realizedπ n :=
  Localization.fac _ (realizedπ_inverts n) _

/-- The positive homotopy pro-groups of a pointed pro-homotopy type. -/
def homotopyProπ : Pro.{w, t} HoPointedSSet.{u} ⥤ Pro.{w, t} GrpCat.{u} :=
  Pro.map (homotopyπ n)

end EtaleHomotopy
