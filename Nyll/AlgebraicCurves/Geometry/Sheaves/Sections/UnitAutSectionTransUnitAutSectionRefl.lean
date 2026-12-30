/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction

/-! # Scalars representing automorphisms of the structure sheaf -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open Opposite

variable {Y : Scheme.{u}} (W : Y.Opens)

/-- Automorphisms of the structure module. -/
abbrev StructureAut :=
  @Iso ((W : Scheme.{u}).Modules) _
    (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
    (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)

theorem unitAutSection_eq (e : StructureAut W) :
    unitAutSection W e = W.topIso.hom.hom (unitAutSectionValue W e 1) := rfl

theorem unitAutSection_action (e : StructureAut W) (x : Γ((W : Scheme.{u}), ⊤)) :
    W.topIso.hom.hom (unitAutSectionValue W e x) =
      W.topIso.hom.hom x * unitAutSection W e := by
  rw [unitAutSection_eq, ← map_mul]
  apply congrArg W.topIso.hom.hom
  have linear : unitAutSectionValue W e (x * 1) = x * unitAutSectionValue W e 1 :=
    (e.hom.val.app (op ⊤)).hom.map_smul
      (show (W : Scheme.{u}).ringCatSheaf.obj.obj (op ⊤) from x) (1 : Γ((W : Scheme.{u}), ⊤))
  rwa [mul_one] at linear

theorem unitAutSection_trans (e e' : StructureAut W) :
    unitAutSection W (e ≪≫ e') = unitAutSection W e * unitAutSection W e' :=
  unitAutSection_action W e' (unitAutSectionValue W e 1)

theorem unitAutSection_refl : unitAutSection W (Iso.refl _) = 1 :=
  map_one W.topIso.hom.hom

theorem unitAutSection_mul_symm (e : StructureAut W) :
    unitAutSection W e * unitAutSection W e.symm = 1 := by
  erw [← unitAutSection_trans, Iso.self_symm_id, unitAutSection_refl]

theorem unitAutSection_symm_mul (e : StructureAut W) :
    unitAutSection W e.symm * unitAutSection W e = 1 :=
  (mul_comm _ _).trans (unitAutSection_mul_symm W e)

theorem isUnit_unitAutSection (e : StructureAut W) : IsUnit (unitAutSection W e) :=
  isUnit_iff_exists_inv.mpr ⟨_, unitAutSection_mul_symm W e⟩

theorem unitAutSection_trans_and_unitAutSection_refl :
    (∀ e e' : StructureAut W, unitAutSection W (e ≪≫ e') =
      unitAutSection W e * unitAutSection W e') ∧ unitAutSection W (Iso.refl _) = 1 :=
  ⟨unitAutSection_trans W, unitAutSection_refl W⟩

end AlgebraicGeometry.Scheme.Modules
