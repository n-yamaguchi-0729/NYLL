/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.BoundedSections
import Nyll.EtaleCohomology.Families.CyclicSections
import Nyll.EtaleCohomology.Classical.ConstantModuleComparison
import Mathlib.GroupTheory.OrderOfElement

/-!
# Finite constants detecting sections of local systems

The constant sheaf of integers need not lie in the finite monodromy
category. For a given finite local system, a single finite cyclic
quotient of it detects all sections. Its monodromy is trivial.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.ConstantSheaf
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

variable (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.obj]
    (x : GeometricPoint X.obj) {F : Sheaf X.obj.smallEtaleTopology Ab.{u + 1}}

include x in
/-- The sections of a finite local system on a connected scheme form
a finite group. -/
theorem finite_sections (hF : IsFiniteSystem B X F) : Finite (sectionSource X.obj ⟶ F) := by
  let M := sectionModule B X x hF
  have : Finite M.obj.obj.obj.V := M.property
  let e : (sectionSource X.obj ⟶ F) ≃+ M.obj.obj.obj.addInvariants :=
    invariantSections B X x hF
  exact Finite.of_injective (fun s => (e s).val)
    (fun _ _ h => e.injective (Subtype.ext h))

/-- Factor all the sections through the same finite local system with
trivial monodromy. No choice of a trivialization of the target occurs. -/
theorem exists_constant_section_quotient (hF : IsFiniteSystem B X F) :
    ∃ (Q : Sheaf X.obj.smallEtaleTopology Ab.{u + 1}) (hQ : IsFiniteSystem B X Q)
      (q : sectionSource X.obj ⟶ Q), Epi q ∧
      (∀ (σ : EtaleFundamentalGroup X.obj x) (v : (sectionModule B X x hQ).obj.obj.obj.V),
        ((sectionModule B X x hQ).obj.obj.obj.ρ σ).asHom v = v) ∧
      ∀ s : sectionSource X.obj ⟶ F, ∃ t : Q ⟶ F, q ≫ t = s := by
  let N := Nat.card (sectionSource X.obj ⟶ F)
  have := finite_sections B X x hF
  have : NeZero N := ⟨Nat.card_pos.ne'⟩
  let Q := (forgetZMod N X.obj).obj (constantZMod.{0} N X.obj)
  have hz := zmodFiniteTypeLocallyConstant_constantZMod (ℓ := N) X.obj
  have hQ : IsFiniteSystem B X Q := isFiniteLocallyConstant_toBoundedSite_forgetZMod hz
  let V := forget₂ (ModuleCat.{u + 1} (ZMod N)) AddCommGrpCat.{u + 1}
  have : X.obj.smallEtaleTopology.PreservesSheafification V :=
    Stacks.ModuleSheaf.preservesSheafification_forget₂.{u + 1} (ZMod N) X.obj.smallEtaleTopology
  let e : (constantSheaf X.obj.smallEtaleTopology Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod N))) ≅ Q :=
    ((constantCommuteCompose X.obj.smallEtaleTopology V).app
      (ModuleCat.of (ZMod N) (ULift.{u + 1} (ZMod N)))).symm
  obtain ⟨q, hq, hf⟩ := exists_cyclic_section_quotient X.obj N e
  refine ⟨Q, hQ, q, hq, ?_, fun s => hf s card_nsmul_eq_zero'⟩
  exact (card_zmodGeometricFibre_constant_and_smul (B := B) (X := X) (x := x) hz).2

end EtaleCohomology.Families
