/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ResolutionPullback

/-!
# The degreewise generator of the simplex resolution

The identity simplex in each degree defines a map from a constant
sheaf to the restriction of the corresponding resolution term. This
map realizes the adjunction used to identify the first page. Its
sections are computed using the same simplex on every base.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open EtaleOpen

private theorem systemAdjunction_homEquiv_app
    (X : SimplicialObject Scheme.{u}) (S : (SimplexCategoryᵒᵖ)ᵒᵖ ⥤ Ab.{u + 1})
    (F : AbelianSheaf X) (h : (sheafOfSystem X Ab.{u + 1}).obj S ⟶ F)
    (n : (SimplexCategoryᵒᵖ)ᵒᵖ) :
    ((systemAdjunction X Ab.{u + 1}).homEquiv S F h).app n =
      ((sheafificationAdjunction (etaleTopology X) Ab.{u + 1}).homEquiv
        ((projection X).op ⋙ S) F h).app ((whole X).op.obj n) := by
  unfold systemAdjunction
  erw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit, NatTrans.comp_app,
    Adjunction.whiskerLeft_unit_app_app, Adjunction.op_unit_app]
  have he : (projectionAdjunction X).counit.app n.unop = 𝟙 _ := rfl
  erw [he, op_id, S.map_id, Category.id_comp]
  rfl

namespace SimplexResolution

variable (X : SimplicialObject Scheme.{u}) (R : Ab.{u + 1}) (p : ℕ)

/-- The generator at a simplicial level, adjoint to the comparison with left extension. -/
def levelGenerator :
    (constantSheaf (X _⦋p⦌).smallEtaleTopology Ab.{u + 1}).obj R ⟶
      (restrictSheaf X (op ⦋p⦌) Ab.{u + 1}).obj ((sheafTower X R).obj (p + 1)) :=
  (restrictionLeftAdjunction X (op ⦋p⦌) Ab.{u + 1}).homEquiv _ _ (termIsoExtension X R p).inv

/-- Evaluating on the generator agrees with the representability equivalence. -/
theorem levelGenerator_homEquiv (F : AbelianSheaf X) (h : (sheafTower X R).obj (p + 1) ⟶ F) :
    (constantSheafAdj _ _ (isTerminalIdentity (X _⦋p⦌))).homEquiv R _
      (levelGenerator X R p ≫ (restrictSheaf X (op ⦋p⦌) Ab.{u + 1}).map h) =
    sheafHomEquiv X R p F h := by
  let P := (sheafTower X R).obj (p + 1)
  have e : (termIsoExtension X R p).inv =
      ((extAdjunction X p).homEquiv R P).symm (sheafHomEquiv X R p P (𝟙 _)) := rfl
  have he : (extAdjunction X p).homEquiv R F ((termIsoExtension X R p).inv ≫ h) =
      sheafHomEquiv X R p F h := by
    rw [e, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
      ← sheafHomEquiv_naturality, Category.id_comp]
  unfold extAdjunction at he
  erw [Adjunction.comp_homEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_right] at he
  exact he

/-- The summand indexed by the identity simplex, independent of the base. -/
abbrev systemGenerator (R : Ab.{u + 1}) (p : ℕ) :
    R ⟶ (system R (p + 1)).obj (op (op ⦋p⦌)) :=
  (SSet.stdSimplex.{0}.obj ⦋p⦌).ιChainComplex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌))

/-- The section of the identity simplex computed by the system adjunction. -/
theorem sheafHomEquiv_system (F : AbelianSheaf X) (h : (sheafTower X R).obj (p + 1) ⟶ F) :
    sheafHomEquiv X R p F h =
      systemGenerator R p ≫ ((systemAdjunction X Ab.{u + 1}).homEquiv (system R (p + 1)) F
        ((systemSheafIso X R (p + 1)).hom ≫ h)).app (op (op ⦋p⦌)) := by
  have e : (systemSheafIso X R (p + 1)).hom = 𝟙 _ :=
    (presheafToSheaf (etaleTopology X) Ab.{u + 1}).map_id _
  erw [systemAdjunction_homEquiv_app, e, Category.id_comp]
  rfl

end SimplexResolution

end EtaleHomotopy
