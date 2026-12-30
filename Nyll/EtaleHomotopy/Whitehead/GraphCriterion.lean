/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.PullCriterion
public import Nyll.EtaleHomotopy.Whitehead.TruncatedDetection

/-!
# Extension and equality on graph presentations

The graph projection is invertible for pointed cylinder homotopy classes.
Both tests for a pro-map can thus be made using strict refinements of
monomorphisms. Only tests into truncated singular models are needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy.Whitehead.Stage

open Coskeleton PointedSSet HomotopyCategory

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q} (r : Stage f)
  (T : HomotopyCategory.{u})

/-- Extend any prescribed class after refining. -/
def Extends : Prop :=
  ∀ x : quotient.obj r.X ⟶ T, ∃ (s : Stage f) (d : Refinement s r) (y : quotient.obj s.B ⟶ T),
    quotient.map s.inc ≫ y = quotient.map d.src ≫ x

/-- Detect equality of ambient classes on the subspace, allowing a refinement. -/
def Separates : Prop :=
  ∀ x y : quotient.obj r.B ⟶ T, quotient.map r.inc ≫ x = quotient.map r.inc ≫ y →
    ∃ (s : Stage f) (d : Refinement s r), quotient.map d.tgt ≫ x = quotient.map d.tgt ≫ y

@[reassoc]
theorem inclusion_class :
    quotient.map r.inc ≫ r.projectionIso.hom = singularQuotient.map r.a.hom := by
  change quotient.map r.inc ≫ quotient.map (Graph.projection r.X r.Y) = _
  rw [← quotient.map_comp, Graph.inclusion_projection]
  exact r.map_spec

variable (f)

theorem bijective_pull (ha : ∀ r : Stage f, r.Extends T) (hb : ∀ r : Stage f, r.Separates T) :
    Function.Bijective (((Pro.map (connectedInclusion ⋙ singularQuotient)).map f).pull :
      ((Pro.map (connectedInclusion ⋙ singularQuotient)).obj Q).To T → _) := by
  constructor
  · refine pull_injective f _ _ fun r x y e ↦ ?_
    obtain ⟨s, d, h⟩ := hb r (r.projectionIso.hom ≫ x) (r.projectionIso.hom ≫ y)
      (by erw [← Category.assoc, r.inclusion_class, ← Category.assoc, r.inclusion_class]; exact e)
    refine ⟨s, d, ?_⟩
    apply (cancel_epi s.projectionIso.hom).mp
    erw [← Category.assoc (quotient.map d.tgt) r.projectionIso.hom x,
      ← Category.assoc (quotient.map d.tgt) r.projectionIso.hom y, d.tgt_spec,
      Category.assoc s.projectionIso.hom _ x, Category.assoc s.projectionIso.hom _ y] at h
    exact h
  · refine pull_surjective f _ _ fun r x ↦ ?_
    obtain ⟨s, d, y, h⟩ := ha r x
    refine ⟨s, d, s.projectionIso.inv ≫ y, ?_⟩
    erw [← s.inclusion_class, Category.assoc, Iso.hom_inv_id_assoc, h, d.src_spec]
    rfl

theorem weakEquivalence_of_tests
    (ha : ∀ (r : Stage f) (T : HoPointedSSet.{u}) (k : ℕ),
      r.Extends ((coskeleton (k + 1)).obj (singularQuotient.obj T)))
    (hb : ∀ (r : Stage f) (T : HoPointedSSet.{u}) (k : ℕ),
      r.Separates ((coskeleton (k + 1)).obj (singularQuotient.obj T))) :
    proWeakEquivalences ((Pro.map connectedInclusion).map f) := by
  have h (T : HoPointedSSet.{u}) (k : ℕ) :
      TruncatedTest ((Pro.map connectedInclusion).map f) T k := by
    have e := bijective_pull f ((coskeleton (k + 1)).obj (singularQuotient.obj T))
      (fun r ↦ ha r T k) (fun r ↦ hb r T k)
    rw [Pro.map_comp] at e
    exact e
  exact weakEquivalence_of_truncatedTest _ (fun _ ↦ h _) (fun _ ↦ h _)

end EtaleHomotopy.Whitehead.Stage
