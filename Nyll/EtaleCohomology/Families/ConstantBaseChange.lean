/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.ProperBaseChange
public import Nyll.EtaleCohomology.Families.LiftedConstant
public import Nyll.EtaleCohomology.Classical.ConstantModuleComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionCoefficientsDirectSums

/-!
# The family of comparisons on constant coefficients

Use an arbitrary additive coefficient map between two constant groups,
including reduction from one coefficient ring to another. Invertibility
uses a torsion module structure. The coherence statement does not
require the coefficient map to preserve any such auxiliary structure.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

section

variable {C D E F G : Type*}
    [Category* C] [Category* D] [Category* E] [Category* F] [Category* G]
    (L : C ⥤ D) (R : C ⥤ E) (U : D ⥤ F) (V : E ⥤ G)
    (P : D ⥤ E) (Q : F ⥤ G) (α : U ⋙ Q ⟶ P ⋙ V) (β : L ⋙ P ⟶ R)

/-- Paste the image square with the comparison on a family of coefficients. -/
def coefficientBaseChange : (L ⋙ U) ⋙ Q ⟶ R ⋙ V where
  app A := α.app (L.obj A) ≫ V.map (β.app A)
  naturality A B a := by
    have h₁ := α.naturality (L.map a)
    have h₂ := β.naturality a
    simp only [Functor.comp_map] at h₁ h₂ ⊢
    rw [← Category.assoc, h₁, Category.assoc, ← V.map_comp, h₂,
      V.map_comp, Category.assoc]

-- Transport invertibility across the coefficient isomorphism before
-- specializing the square to higher direct images.
private theorem isIso_coefficientBaseChange (A : C) {M : D} (j : L.obj A ≅ M)
    (ha : IsIso (α.app M)) [IsIso (β.app A)] :
    IsIso ((coefficientBaseChange L R U V P Q α β).app A) := by
  have : IsIso (α.app (L.obj A)) := (NatTrans.isIso_app_iff_of_iso α j).mpr ha
  dsimp only [coefficientBaseChange]
  exact IsIso.comp_isIso

end

variable {X Y T Z : Scheme.{u}} (b : Z ⟶ Y) (g : X ⟶ Y) (h : T ⟶ Z) (e : T ⟶ X)
    (w : h ≫ b = e ≫ g)

/-- Comparison for a square as a transformation in the coefficient group. -/
def constantBaseChange (i : ℕ) :
    (liftedConstant X ⋙ (smallEtalePushforwardAb g).rightDerived i) ⋙ smallEtalePullbackAb b ⟶
      liftedConstant T ⋙ (smallEtalePushforwardAb h).rightDerived i :=
  coefficientBaseChange (liftedConstant X) (liftedConstant T)
    ((smallEtalePushforwardAb g).rightDerived i) ((smallEtalePushforwardAb h).rightDerived i)
    (smallEtalePullbackAb e) (smallEtalePullbackAb b)
    (higherBaseChangeMapAb b g h e w i) (liftedConstantPullback e)

/-- In a proper Cartesian square the comparison is invertible for the
additive group of a torsion ring, in particular at every finite level. -/
theorem isIso_constantBaseChange [IsProper g] (sq : IsPullback e h g b)
    (Λ : Type) [CommRing Λ] {N : ℕ} (hN : 0 < N) (hΛ : (N : Λ) = 0) (i : ℕ) :
    IsIso ((constantBaseChange b g h e sq.w.symm i).app (AddCommGrpCat.of (ULift.{u} Λ))) := by
  let A := AddCommGrpCat.of (ULift.{u} Λ)
  let M : EtaleModules.{u, 0} Λ X := constantModuleSheaf Λ X.smallEtaleTopology
  let j : (liftedConstant X).obj A ≅ (etaleModuleForgetAb.{u, 0} Λ X).obj M :=
    Classical.constantModuleUliftIso Λ X
  have hM : IsTorsionEtaleModule Λ X M :=
    torsionSheafProperty_etaleModuleForget_obj_of_natCast_eq_zero Λ N hN hΛ X M
  exact isIso_coefficientBaseChange (liftedConstant X) (liftedConstant T)
    ((smallEtalePushforwardAb g).rightDerived i) ((smallEtalePushforwardAb h).rightDerived i)
    (smallEtalePullbackAb e) (smallEtalePullbackAb b)
    (higherBaseChangeMapAb b g h e sq.w.symm i) (liftedConstantPullback e) A j
    (isIso_higherBaseChange_of_proper b g h e sq Λ M hM i)

end EtaleCohomology.Families
