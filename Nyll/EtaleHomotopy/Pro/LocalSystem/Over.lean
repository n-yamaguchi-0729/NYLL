/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Pullback
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Cochains over a fixed simplicial set

For a local system on `S`, cochains with its pullbacks are
contravariantly functorial on the slice over `S`. This gives the
coefficient diagrams for the cohomology of inverse systems.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y Z : SSet.{u}} {A : Type s} [Category.{v} A]

variable [HasProducts.{u} A] {S : SSet.{u}} (L : LocalSystem S A)

/-- Pullback along a commuting triangle of simplicial sets. -/
noncomputable def pullAlong {q : X ⟶ S} {r : Y ⟶ S} (f : X ⟶ Y) (h : f ≫ r = q) :
    (L.pullback r).cosimplicial ⟶ (L.pullback q).cosimplicial := by
  subst q
  exact (L.pullback r).pull f

/-- Pullback along an identity triangle is the identity. -/
theorem pullAlong_id (q : X ⟶ S) :
    L.pullAlong (𝟙 X) (Category.id_comp q) = 𝟙 _ :=
  (L.pullback q).pull_id

/-- Pullbacks along triangles respect composition. -/
theorem pullAlong_comp {q : X ⟶ S} {r : Y ⟶ S} {p : Z ⟶ S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ r = q) (k : g ≫ p = r) (e : (f ≫ g) ≫ p = q) :
    L.pullAlong (f ≫ g) e = L.pullAlong g k ≫ L.pullAlong f h := by
  subst q
  subst r
  exact (L.pullback p).pull_comp f g

/-- The pullback cochain functor associated to one coefficient system. -/
noncomputable def over : (Over S)ᵒᵖ ⥤ CosimplicialObject A where
  obj U := (L.pullback U.unop.hom).cosimplicial
  map f := L.pullAlong f.unop.left (Over.w f.unop)
  map_id U := L.pullAlong_id U.unop.hom
  map_comp f g := L.pullAlong_comp g.unop.left f.unop.left (Over.w g.unop)
    (Over.w f.unop) (Over.w (g.unop ≫ f.unop))

/-- Changing the coefficients commutes with pullbacks along triangles. -/
theorem pullAlong_change {L M : LocalSystem S A} (φ : L ⟶ M)
    {q : X ⟶ S} {r : Y ⟶ S} (f : X ⟶ Y) (h : f ≫ r = q) :
    changeMap ((pullbackFunctor A r).map φ) ≫ M.pullAlong f h =
      L.pullAlong f h ≫ changeMap ((pullbackFunctor A q).map φ) := by
  subst q
  exact pull_change ((pullbackFunctor A r).map φ) f

/-- The functor of cochains on the slice is functorial in local systems. -/
noncomputable def overFunctor (S : SSet.{u}) (A : Type s) [Category.{v} A]
    [HasProducts.{u} A] :
    LocalSystem S A ⥤ (Over S)ᵒᵖ ⥤ CosimplicialObject A where
  obj := over
  map φ :=
    { app := fun U ↦ changeMap ((pullbackFunctor A U.unop.hom).map φ)
      naturality := fun {_ _} f ↦ (pullAlong_change φ f.unop.left (Over.w f.unop)).symm }
  map_id L := NatTrans.ext (funext fun U ↦
    ((pullbackFunctor A U.unop.hom ⋙ cosimplicialFunctor _ A).map_id L))
  map_comp φ ψ := NatTrans.ext (funext fun U ↦
    ((pullbackFunctor A U.unop.hom ⋙ cosimplicialFunctor _ A).map_comp φ ψ))

end EtaleHomotopy.LocalSystem
