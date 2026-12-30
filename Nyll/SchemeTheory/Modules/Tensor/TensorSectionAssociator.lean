/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionSheafification
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.SheafificationMonoidal

/-! # Associativity on sections

The presheaf map for tensor sections is the tensorator of the right
adjoint to sheafification. Evaluate its associativity law on a pure tensor.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Opposite TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The presheaf underlying a sheaf of modules. -/
noncomputable abbrev underlyingModules (X : Scheme.{u}) : X.Modules ⥤ X.PresheafOfModules :=
  SheafOfModules.toPMod X.sheaf.obj X.ringCatSheaf.property

noncomputable local instance underlyingModulesLax (X : Scheme.{u}) :
    (underlyingModules X).LaxMonoidal :=
  (SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).rightAdjointLaxMonoidal

private theorem mapped (A B : X.Modules) (g : A ⟶ B) :
    (underlyingModules X).map g = g.val := rfl

private theorem obj_val (A : X.Modules) : (underlyingModules X).obj A = A.val := rfl

private theorem tensor_comparison (L M : X.Modules) :
    let a := SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property
    (tensorIsoSheafify L M).hom = Functor.OplaxMonoidal.δ (Modules.sheafify X) L.val M.val ≫
      (a.counit.app L ⊗ₘ a.counit.app M) := rfl

private theorem mu_sections (A B : X.Modules) :
    Functor.LaxMonoidal.μ (underlyingModules X) A B = tensorSectionsHom A B := by
  unfold underlyingModulesLax
  erw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit]
  unfold tensorSectionsHom
  dsimp only [obj_val, mapped]
  rw [tensor_comparison]

/-- Associativity of the presheaf comparison before evaluation. -/
theorem tensorSectionsHom_assoc (L M N : X.Modules) :
    tensorSectionsHom L M ▷ N.val ≫ tensorSectionsHom (L ⊗ M) N ≫
        (α_ L M N).hom.val =
      (α_ L.val M.val N.val).hom ≫ L.val ◁ tensorSectionsHom M N ≫
        tensorSectionsHom L (M ⊗ N) := by
  have h := Functor.LaxMonoidal.associativity (underlyingModules X) L M N
  simp only [mu_sections] at h
  dsimp only [mapped, obj_val] at h
  exact h

/-- The associator sends a tensor of three local sections to the other parenthesization. -/
theorem associator_hom_app_tensorSections {L M N : X.Modules} {U : X.Opens}
    (l : Γ(L, U)) (m : Γ(M, U)) (n : Γ(N, U)) :
    (α_ L M N).hom.app U (tensorSections (L := L ⊗ M) (M := N) (tensorSections l m) n) =
      tensorSections (L := L) (M := M ⊗ N) l (tensorSections m n) := by
  let z : ((L.val ⊗ M.val) ⊗ N.val).obj (op U) :=
    (l ⊗ₜ[Γ(X, U)] m) ⊗ₜ[Γ(X, U)] n
  exact congrArg (fun f : (L.val ⊗ M.val) ⊗ N.val ⟶ (L ⊗ (M ⊗ N)).val =>
    f.app (op U) z) (tensorSectionsHom_assoc L M N)

end AlgebraicGeometry.Scheme.Modules
