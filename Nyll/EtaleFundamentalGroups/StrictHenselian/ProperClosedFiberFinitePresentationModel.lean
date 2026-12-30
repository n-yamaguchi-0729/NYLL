/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper

public import StacksFrontier.AlgebraicGeometry.Limits.ProperFinitePresentationLimit
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.BaseChange
public import Nyll.SchemeTheory.FiniteEtale.InverseLimitModel
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# A proper finite-presentation thickening carrying a given closed-fiber cover

Use the Stacks closed immersion system of proper finitely presented
schemes. Changing base to the residue field preserves its limit, so
Stacks 0BTV gives a model of the cover at a stage of this same system.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.FiniteEtale

/-- A given finite-etale cover of the closed fiber of an arbitrary proper
family descends to the closed fiber of an actual proper finitely presented
thickening. The original scheme, structure map, Cartesian closed-fiber
square, residue projection, and native cover recovery are all retained. -/
theorem exists_proper_finitePresentation_closedFiber_model
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (V : FiniteEtale (Limits.pullback f
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))) :
    ∃ (Y : Scheme.{u}) (i : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of R)),
      IsClosedImmersion i ∧ IsProper g ∧ LocallyOfFinitePresentation g ∧ i ≫ g = f ∧
      ∃ p : Limits.pullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ⟶
          Limits.pullback g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))),
        IsPullback
          (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) p i
          (pullback.fst g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) ∧
        p ≫ pullback.snd g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) =
          pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ∧
        ∃ W : FiniteEtale (Limits.pullback g
            (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))),
          Nonempty ((FiniteEtale.pullback p).obj W ≅ V) := by
  obtain ⟨I, order, inhabited, directed, D, t, p, limit, compatible, models, maps, legs⟩ :=
    exists_isLimit_isProper_finitePresentation_isClosedImmersion f
  let c : Cone D := Cone.mk X p
  have over (j : Iᵒᵖ) : c.π.app j ≫ t.app j = f := NatTrans.congr_app compatible j
  let ρ := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let B := Spec (CommRingCat.of (IsLocalRing.ResidueField R))
  let F := Over.pullback ρ ⋙ Over.forget B
  let E := Over.lift D t ⋙ F
  let d := F.mapCone (Over.liftCone D t c f over)
  have : CategoryTheory.IsConnected Iᵒᵖ := IsCofiltered.isConnected _
  have hd : IsLimit d :=
    isLimitOfPreserves F (Over.isLimitLiftCone D t c f over limit)
  have : ∀ {i j : Iᵒᵖ} (h : i ⟶ j), IsAffineHom (E.map h) := by
    intro i j h
    have : IsClosedImmersion (E.map h) :=
      MorphismProperty.overPullbackMap (P := @IsClosedImmersion) ρ
        ((Over.lift D t).map h) (maps i j h)
    infer_instance
  have : ∀ j, CompactSpace (E.obj j) := by
    intro j
    have : IsProper (t.app j) := (models j).1
    change CompactSpace (Limits.pullback (t.app j) ρ : Scheme.{u})
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd (t.app j) ρ)
  have : ∀ j, QuasiSeparatedSpace (E.obj j) := by
    intro j
    have : IsProper (t.app j) := (models j).1
    change QuasiSeparatedSpace (Limits.pullback (t.app j) ρ : Scheme.{u})
    exact quasiSeparatedSpace_of_quasiSeparated (pullback.snd (t.app j) ρ)
  obtain ⟨j, W, recovery⟩ := exists_inverse_limit_model E d hd V
  let a := (Over.liftCone D t c f over).π.app j
  exact ⟨D.obj j, p.app j, t.app j, legs j, (models j).1, (models j).2.1, over j,
    d.π.app j, overPullback_isPullback ρ _ _ a, overPullback_map_left_snd ρ a, W, recovery⟩

end AlgebraicGeometry.FiniteEtale
