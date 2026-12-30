/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.Sections
public import Mathlib.Data.ZMod.Basic
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Factoring torsion sections

To use the finite monodromy equivalence on a section, first factor it
through the finite constant sheaf of the same exponent. The quotient
out of the sheaf of integers is epi, also after inverse image.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

private def reduceSection (N : ℕ) :
    AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (ULift.{u} (ZMod N)) :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((Int.castAddHom (ZMod N)).comp AddEquiv.ulift.toAddMonoidHom))

private instance (N : ℕ) : Epi (reduceSection.{u} N) :=
  (AddCommGrpCat.epi_iff_surjective _).mpr fun a => by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective a.down
    exact ⟨ULift.up z, congrArg ULift.up hz⟩

private theorem reduceSection_factor {A : AddCommGrpCat.{u}} {N : ℕ}
    (x : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A) (hx : N • x = 0) :
    ∃ y : AddCommGrpCat.of (ULift.{u} (ZMod N)) ⟶ A, reduceSection N ≫ y = x := by
  let f := x.hom.comp (AddEquiv.ulift.symm : ℤ ≃+ ULift.{u} ℤ).toAddMonoidHom
  have hf : f N = 0 := by
    rw [← Nat.smul_one_eq_cast, map_nsmul]
    exact ConcreteCategory.congr_hom hx (ULift.up (1 : ℤ))
  let y := (ZMod.lift N ⟨f, hf⟩).comp (AddEquiv.ulift : ULift.{u} (ZMod N) ≃+ _).toAddMonoidHom
  refine ⟨AddCommGrpCat.ofHom y, AddCommGrpCat.hom_ext (AddMonoidHom.ext ?_)⟩
  rintro ⟨z⟩
  exact ZMod.lift_coe N ⟨f, hf⟩ z

/-- Every section killed by `N` factors through the reduction of the
constant sheaf of integers modulo `N`. The same quotient works for all
the sections of a sheaf of exponent `N`. -/
theorem exists_cyclic_section_quotient (X : Scheme.{u}) (N : ℕ)
    {Q : Sheaf X.smallEtaleTopology Ab.{u + 1}}
    (e : (constantSheaf X.smallEtaleTopology Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod N))) ≅ Q) :
    ∃ q : sectionSource X ⟶ Q, Epi q ∧
      ∀ {F : Sheaf X.smallEtaleTopology Ab.{u + 1}} (s : sectionSource X ⟶ F),
        N • s = 0 → ∃ t : Q ⟶ F, q ≫ t = s := by
  let c := constantSheaf X.smallEtaleTopology Ab.{u + 1}
  let a := smallEtaleConstantAdj X
  have : c.IsLeftAdjoint := ⟨_, ⟨a⟩⟩
  refine ⟨c.map (reduceSection N) ≫ e.hom, inferInstance, ?_⟩
  intro F s hs
  have h : N • a.homAddEquiv _ F s = 0 := by rw [← map_nsmul, hs, map_zero]
  obtain ⟨y, hy⟩ := reduceSection_factor _ h
  refine ⟨e.inv ≫ (a.homEquiv _ _).symm y, ?_⟩
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  apply (a.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
  exact hy

end EtaleCohomology.Families
