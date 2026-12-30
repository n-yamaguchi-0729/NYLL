/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.Sections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkOfDerivedPushforward
public import StacksFrontier.CategoryTheory.Adjunction.LeftAdjointCompIsoHomEquiv
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Values of sections under pullback

Global sections corepresented by the constant integer sheaf are
identified with the usual global sections. This identification
intertwines the two concrete constructions of restriction.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

variable (X : Scheme.{u})

/-- Evaluation at the identity object of the étale site. -/
abbrev terminalSections :=
  (sheafSections X.smallEtaleTopology Ab.{u + 1}).obj (op (Scheme.Etale.mk (𝟙 X)))

/-- Evaluation of an integer-sheaf morphism on the section one. -/
def terminalSectionIso : preadditiveCoyoneda.obj (op (sectionSource X)) ≅ terminalSections X :=
  NatIso.ofComponents (fun F =>
    (((smallEtaleConstantAdj X).homAddEquiv (AddCommGrpCat.of (ULift.{u + 1} ℤ)) F).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv _)).toAddCommGrpIso) (by
    intro F G f
    apply ConcreteCategory.hom_ext
    intro x
    change (sectionSource X ⟶ F) at x
    exact ConcreteCategory.congr_hom
      ((smallEtaleConstantAdj X).homEquiv_naturality_right x f) (ULift.up (1 : ℤ)))

/-- Global sections as sections over the terminal object. -/
abbrev globalTerminalIso :=
  Sheaf.ΓNatIsoSheafSections X.smallEtaleTopology Ab.{u + 1} (isTerminalEtaleMkId X)

/-- The global section corresponding to a morphism from the integer sheaf. -/
def sectionValueIso : preadditiveCoyoneda.obj (op (sectionSource X)) ≅
    Sheaf.Γ X.smallEtaleTopology Ab.{u + 1} :=
  terminalSectionIso X ≪≫ (globalTerminalIso X).symm

variable {X} {Y : Scheme.{u}} (f : X ⟶ Y) {F : Sheaf Y.smallEtaleTopology Ab.{u + 1}}

private abbrev terminalRestriction :=
  Stacks.Sites.sectionsPullbackComparison (smallEtaleBaseChange f) Ab.{u + 1}
    Y.smallEtaleTopology X.smallEtaleTopology (smallEtaleAdjunctionAb f)
    (smallEtaleBaseChangeLift f (Scheme.Etale.mk (𝟙 Y)) f (Category.comp_id f))

private theorem terminalRestriction_eq :
    (terminalRestriction f).app F =
      (terminalSections Y).map ((smallEtaleAdjunctionAb f).unit.app F) ≫
        (smallEtalePushforwardAbΓIso f).hom.app ((smallEtalePullbackAb f).obj F) := by
  rw [smallEtalePushforwardAbΓIso_hom_app]
  have e := (smallEtaleBaseChangeFinalIsTerminal f).hom_ext
    (smallEtaleBaseChangeLift f (Scheme.Etale.mk (𝟙 Y)) f (Category.comp_id f))
    ((smallEtaleBaseChangeFinalIsTerminal f).from (Scheme.Etale.mk (𝟙 X)))
  rw [← e]
  rfl

private theorem terminalRestriction_homEquiv (x : sectionSource Y ⟶ F) :
    (smallEtaleConstantAdj X).homEquiv (AddCommGrpCat.of (ULift.{u + 1} ℤ))
        ((smallEtalePullbackAb f).obj F) (pullSection f x) =
      (smallEtaleConstantAdj Y).homEquiv (AddCommGrpCat.of (ULift.{u + 1} ℤ)) F x ≫
        (terminalRestriction f).app F := by
  have h := Adjunction.homEquiv_leftAdjointCompIso_inv_app (smallEtaleConstantAdj Y)
    (smallEtaleAdjunctionAb f) (smallEtaleConstantAdj X) (smallEtalePushforwardAbΓIso f)
    x (𝟙 ((smallEtalePullbackAb f).obj F))
  have hu : (smallEtaleAdjunctionAb f).homEquiv F _ (𝟙 ((smallEtalePullbackAb f).obj F)) =
      (smallEtaleAdjunctionAb f).unit.app F :=
    (smallEtaleAdjunctionAb f).homEquiv_id F
  rw [Category.comp_id, hu] at h
  rw [terminalRestriction_eq]
  exact h

private theorem terminalSectionIso_apply (x : sectionSource Y ⟶ F) :
    (terminalSectionIso Y).hom.app F x =
      ((smallEtaleConstantAdj Y).homEquiv (AddCommGrpCat.of (ULift.{u + 1} ℤ)) F x)
        (ULift.up (1 : ℤ)) := rfl

private theorem terminalSectionIso_pull (x : sectionSource Y ⟶ F) :
    (terminalSectionIso X).hom.app _ (pullSection f x) =
      (terminalRestriction f).app F ((terminalSectionIso Y).hom.app F x) := by
  rw [terminalSectionIso_apply, terminalSectionIso_apply, terminalRestriction_homEquiv]
  exact CategoryTheory.comp_apply _ _ _

/-- Pullback by the canonical integer sheaf comparison is restriction
of actual global sections. -/
theorem sectionValueIso_pull (x : sectionSource Y ⟶ F) :
    (sectionValueIso X).hom.app _ (pullSection f x) =
      (smallEtaleGlobalSectionsRestrictionAb f).app F ((sectionValueIso Y).hom.app F x) := by
  let a := (globalTerminalIso X).app ((smallEtalePullbackAb f).obj F)
  let b := (globalTerminalIso Y).app F
  change a.inv ((terminalSectionIso X).hom.app _ (pullSection f x)) =
    a.inv ((terminalRestriction f).app F (b.hom (b.inv ((terminalSectionIso Y).hom.app F x))))
  rw [Iso.inv_hom_id_apply, terminalSectionIso_pull]

end EtaleCohomology.Families
