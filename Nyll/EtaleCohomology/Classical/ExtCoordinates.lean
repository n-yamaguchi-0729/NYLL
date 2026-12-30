/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ExtTransport
public import StacksFrontier.CategoryTheory.Abelian.ExtUnitAction
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Coordinates for self-extensions

Changing the coefficient object by an isomorphism conjugates both the
extension and the map at the endpoints. We use this for the constant
sheaves on the open and on the closed part.
-/

@[expose] public noncomputable section

universe a b

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Stacks.ExtUnitAction

namespace EtaleCohomology.Classical

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{a} C] [HasExt.{b} D] {X Y : C} {m : ℕ}

/-- Change of endpoints along the same isomorphism. -/
def selfExtCoordinates (e : X ≅ Y) (m : ℕ) : Ext.{a} X X m ≃+ Ext.{a} Y Y m where
  toFun x := sandwich e.inv x e.hom
  invFun y := sandwich e.hom y e.inv
  left_inv x := by
    dsimp only
    rw [sandwich_sandwich, e.hom_inv_id, sandwich_id]
  right_inv y := by
    dsimp only
    rw [sandwich_sandwich, e.inv_hom_id, sandwich_id]
  map_add' x y := by
    rw [sandwich, Ext.add_comp, Ext.comp_add]
    rfl

/-- An isomorphism of pullback functors can be incorporated in the
identification of the coefficient object. -/
theorem selfExtCoordinates_map_iso
    {P Q : C ⥤ D} [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (τ : P ≅ Q) {U : D} (e : Q.obj X ≅ U) (x : Ext.{a} X X m) :
    selfExtCoordinates (τ.app X ≪≫ e) m (x.mapExactFunctor P) =
      selfExtCoordinates e m (x.mapExactFunctor Q) := by
  have h := Ext.mapExactFunctor_comp_mk₀_natTransApp x τ.hom
  change sandwich (e.inv ≫ τ.inv.app X) (x.mapExactFunctor P) (τ.hom.app X ≫ e.hom) =
    sandwich e.inv (x.mapExactFunctor Q) e.hom
  rw [← sandwich_sandwich]
  exact congrArg (fun z => sandwich e.inv z e.hom)
    (eq_sandwich_of_mk₀_comp (τ.app X) (τ.hom.app X)
      (x.mapExactFunctor Q) (x.mapExactFunctor P) h.symm).symm

variable {F : C ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The transport square for the image of an ordinary morphism in Ext. -/
theorem transportsExt_mk₀ {u : F.obj X ⟶ X} {v : F.obj Y ⟶ Y} {f : X ⟶ Y}
    (hf : F.map f ≫ v = u ≫ f) : TransportsExt F u v (Ext.mk₀ f) (Ext.mk₀ f) := by
  unfold TransportsExt
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, hf]

/-- Evaluation of a transported extension with an invertible endpoint. -/
theorem transportsExt_iff_selfExtCoordinates (u : F.obj X ≅ X) (x y : Ext.{a} X X m) :
    TransportsExt F u.hom u.hom x y ↔ selfExtCoordinates u m (x.mapExactFunctor F) = y := by
  unfold TransportsExt
  constructor
  · exact fun h => (eq_sandwich_of_mk₀_comp u u.hom y _ h.symm).symm
  rintro rfl
  change _ = (Ext.mk₀ u.hom).comp (sandwich u.inv _ u.hom) _
  rw [sandwich, Ext.mk₀_comp_mk₀_assoc, u.hom_inv_id, Ext.mk₀_id_comp]

/-- A transport square in isomorphic coordinates. -/
theorem TransportsExt.coordinates {u : F.obj X ⟶ X} {x y : Ext.{a} X X m}
    (h : TransportsExt F u u x y) (e : X ≅ Y) :
    TransportsExt F (F.map e.inv ≫ u ≫ e.hom) (F.map e.inv ≫ u ≫ e.hom)
      (selfExtCoordinates e m x) (selfExtCoordinates e m y) := by
  let v := F.map e.inv ≫ u ≫ e.hom
  have hi : F.map e.inv ≫ u = v ≫ e.inv := by
    dsimp only [v]
    rw [Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hh : F.map e.hom ≫ v = u ≫ e.hom := by
    dsimp only [v]
    rw [← Category.assoc, ← F.map_comp, e.hom_inv_id, F.map_id, Category.id_comp]
  exact (transportsExt_mk₀ hi).comp (h.comp (transportsExt_mk₀ hh) (add_zero m)) (zero_add m)

/-- Transport for all coefficient maps is invariant under a change of coordinates. -/
theorem transportsExt_coordinates_of_forall {x y : Ext.{a} X X m}
    (h : ∀ u : F.obj X ⟶ X, TransportsExt F u u x y) (e : X ≅ Y) (v : F.obj Y ⟶ Y) :
    TransportsExt F v v (selfExtCoordinates e m x) (selfExtCoordinates e m y) := by
  have he : F.map e.inv ≫ (F.map e.hom ≫ v ≫ e.inv) ≫ e.hom = v := by
    rw [Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id,
      ← Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id, Category.id_comp]
  have hv := (h (F.map e.hom ≫ v ≫ e.inv)).coordinates e
  rw [he] at hv
  exact hv

end EtaleCohomology.Classical
