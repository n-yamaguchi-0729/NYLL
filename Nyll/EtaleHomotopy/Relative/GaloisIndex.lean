/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCoverSheets
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleConnectedObjects

/-!
# The index of pointed Galois covers

For a connected scheme with a geometric point, the category of pointed
Galois objects in its finite étale Galois category is a cofiltered thin
category. Every arrow is again an étale surjection of schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {Y : Scheme.{u}} [ConnectedSpace Y] (y : GeometricPoint Y)

/-- The category ET/Y of pointed, connected Galois covers of Y. -/
abbrev PointedGaloisCover := PointedGaloisObject (finiteEtaleFiberFintypeFunctor Y y)

namespace PointedGaloisCover

/-- A Galois cover with a chosen lift exists already over the identity cover. -/
instance : Nonempty (PointedGaloisCover y) := by
  let A : FiniteEtaleOver Y := MorphismProperty.Over.mk ⊤ (𝟙 Y) ⟨inferInstance, inferInstance⟩
  let z : finiteEtaleFiber y A := ⟨y.hom, Category.comp_id _⟩
  obtain ⟨B, _, b, h, _⟩ := exists_hom_from_galois_of_fiber (finiteEtaleFiberFintypeFunctor Y y) A z
  exact ⟨⟨B, b, h⟩⟩

/-- Pointed Galois covers of the same connected scheme have common refinements. -/
instance : IsCofiltered (PointedGaloisCover y) := IsCofiltered.mk

/-- A morphism of connected covers is determined by the image of the marked point. -/
instance : Quiver.IsThin (PointedGaloisCover y) := by
  intro A B
  refine ⟨fun a b => PointedGaloisObject.hom_ext ?_⟩
  exact evaluation_injective_of_isConnected (finiteEtaleFiberFintypeFunctor Y y) A.obj B.obj
    A.pt (a.comp.trans b.comp.symm)

/-- A nonempty finite étale scheme over a connected scheme is surjective. -/
theorem surjective_of_finiteEtale {Z : Scheme.{u}} [Nonempty Z]
    (p : Z ⟶ Y) [Etale p] [IsFinite p] : Surjective p := by
  have hc : IsClopen (Set.range p) := ⟨p.isClosedMap.isClosed_range, p.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty p))⟩

variable {y} (A : PointedGaloisCover y)

/-- Write the distinguished point as a morphism from the given spectrum. -/
def lift : y.source ⟶ A.obj.left := (show finiteEtaleFiber y A.obj from A.pt).val

theorem lift_hom : lift A ≫ A.obj.hom = y.hom :=
  (show finiteEtaleFiber y A.obj from A.pt).property

/-- The underlying scheme is connected. -/
instance connected : ConnectedSpace A.obj.left :=
  connectedSpace_left_of_isConnected A.obj A.isGalois.toIsConnected

/-- The structure map is surjective. -/
instance surjective : Surjective A.obj.hom :=
  surjective_of_finiteEtale (Y := Y) (Z := A.obj.left) A.obj.hom

variable {A} {B : PointedGaloisCover y} (a : A ⟶ B)

theorem lift_map : lift A ≫ a.val.left = lift B :=
  congrArg (fun z : finiteEtaleFiber y B.obj => z.val) a.comp

/-- Arrows in this index are étale on schemes. -/
instance etale_map : Etale a.val.left := etale_hom_left a.val

/-- Arrows in this index are finite on schemes. -/
instance finite_map : IsFinite a.val.left := isFinite_hom_left a.val

/-- Arrows in this index are surjective on schemes. -/
instance surjective_map : Surjective a.val.left :=
  surjective_of_finiteEtale a.val.left

end PointedGaloisCover

end EtaleHomotopy
