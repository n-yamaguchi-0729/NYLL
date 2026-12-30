/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.CoskeletalTests
public import Nyll.EtaleHomotopy.Whitehead.SingularFunctor
public import Nyll.EtaleHomotopy.Whitehead.TowerDetection

/-!
# Detection by pointed maps into truncated spaces

The sharp tower is computed on singular complexes modulo pointed
cylinder homotopies. It suffices that pullback be bijective on
maps to the ordinary coskeleta of the singular complexes of the
source and target stages. Only these particular test objects occur.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy.Coskeleton

open PointedSSet HomotopyCategory

/-- A stage of the derived tower is computed via the ordinary coskeleton
on the pointed cylinder quotient, followed by localization. -/
def singularQuotientLevelIso (k : ℕᵒᵖ) :
    onHomotopy.{u}.flip.obj k ≅
      singularQuotient ⋙ coskeleton (k.unop + 1) ⋙ toLocalization := by
  refine (Localization.fullyFaithfulWhiskeringLeft pointedHomotopyType
    pointedWeakEquivalences HoPointedSSet).preimageIso ?_
  exact Functor.isoWhiskerRight onHomotopyIso ((evaluation _ _).obj k) ≪≫
    (Functor.isoWhiskerRight singularQuotientIso
      (coskeleton (k.unop + 1) ⋙ toLocalization)).symm

/-- Applying singular realization to the stages of a pro-object. -/
abbrev singularPro := Pro.map.{w, t} singularQuotient.{u}

variable {X Y : Pro.{w, t} HoPointedSSet.{u}} (f : X ⟶ Y)

/-- A test by pointed cylinder homotopy classes with one target. -/
def TruncatedTest (T : HoPointedSSet.{u}) (k : ℕ) : Prop :=
  Function.Bijective ((singularPro.map f).pull :
    (singularPro.obj Y).To ((coskeleton (k + 1)).obj (singularQuotient.obj T)) → _)

/-- Bijections into the coskeleta of the original stages give a weak equivalence. -/
theorem weakEquivalence_of_truncatedTest
    (hX : ∀ (i : X.I) (k : ℕ), TruncatedTest f (X.diagram.obj i) k)
    (hY : ∀ (j : Y.I) (k : ℕ), TruncatedTest f (Y.diagram.obj j) k) :
    proWeakEquivalences f := by
  refine Pro.Tower.isIso_map_of_levels onHomotopy f fun k ↦ ?_
  apply (NatIso.isIso_map_iff (Pro.mapNatIso (singularQuotientLevelIso k)) f).mpr
  rw [Pro.map_comp, Pro.map_comp]
  have := isIso_coskeleton (k.unop + 1) (singularPro.map f) (fun i ↦ hX i k.unop)
    (fun j ↦ hY j k.unop)
  exact inferInstanceAs (IsIso ((Pro.map toLocalization).map
    ((Pro.map (coskeleton (k.unop + 1))).map (singularPro.map f))))

end EtaleHomotopy.Coskeleton
