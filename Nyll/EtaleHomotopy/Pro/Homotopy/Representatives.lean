/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Equality
public import Nyll.EtaleHomotopy.Pro.Homotopy.Pro
public import Nyll.EtaleHomotopy.Pro.Cohomology.Continuous
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Homotopy
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Pro

/-!
# Homotopies of pro-morphism representatives

Two pro-morphisms may be compared separately at each target stage.
If they admit homotopic representatives there, they have the same
image in the pro-homotopy category and act identically on continuous
cohomology and on isomorphism classes of local systems.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t u v s

namespace EtaleHomotopy.ProSSet

variable {X Y : Pro.{w, t} SSet.{u}}

/-- At every stage of the target the maps admit simplicially homotopic
representatives on one stage of the source. -/
def HomotopicRepresentatives (f g : X ⟶ Y) : Prop :=
  ∀ j, ∃ (i : X.I) (a b : X.diagram.obj i ⟶ Y.diagram.obj j),
    X.stage i a = f.app j ∧ X.stage i b = g.app j ∧ Nonempty (SSet.Homotopy a b)

/-- For strict maps it suffices to compare the two diagram maps after
common refinement, independently at each target stage. -/
theorem homotopicRepresentatives_of_refinement {a b : Y.I ⥤ X.I}
    {φ : a ⋙ X.diagram ⟶ Y.diagram} {ψ : b ⋙ X.diagram ⟶ Y.diagram}
    (h : ∀ j, ∃ (k : X.I) (u : k ⟶ a.obj j) (v : k ⟶ b.obj j),
      Nonempty (SSet.Homotopy (X.diagram.map u ≫ φ.app j) (X.diagram.map v ≫ ψ.app j))) :
    HomotopicRepresentatives (Pro.strict a φ : X ⟶ Y) (Pro.strict b ψ) := by
  intro j
  obtain ⟨k, u, v, h'⟩ := h j
  exact ⟨k, _, _, X.stage_refine u (φ.app j), X.stage_refine v (ψ.app j), h'⟩

namespace HomotopicRepresentatives

variable {f g : X ⟶ Y} (h : HomotopicRepresentatives f g)

include h

/-- Homotopy on representatives yields equality in the pro-category of
homotopy types. -/
theorem map_eq : toProHoSSet.map f = toProHoSSet.map g := by
  refine Pro.hom_ext fun (j : Y.I) ↦ ?_
  obtain ⟨i, a, b, ha, hb, ⟨H⟩⟩ := h j
  change Pro.mapTo simplicialHomotopyType X (f.app j) =
    Pro.mapTo simplicialHomotopyType X (g.app j)
  rw [← ha, ← hb, Pro.mapTo_stage, Pro.mapTo_stage, simplicialHomotopyType_map_eq_of_homotopy H]

/-- The continuous extension of any contravariant homotopy invariant
takes the same value on the given maps. -/
theorem extendMap_eq {A : Type s} [Category.{v} A] [HasFilteredColimitsOfSize.{t, w} A]
    (F : SSet.{u}ᵒᵖ ⥤ A)
    (hF : ∀ {P Q : SSet.{u}} {a b : P ⟶ Q}, SSet.Homotopy a b → F.map a.op = F.map b.op) :
    Pro.extendMap F f = Pro.extendMap F g := by
  refine Pro.extend_hom_ext F Y fun j ↦ ?_
  obtain ⟨i, a, b, ha, hb, ⟨H⟩⟩ := h j
  rw [Pro.extendι_map, Pro.extendι_map, ← ha, ← hb, Pro.extendClass_stage,
    Pro.extendClass_stage, hF H]

/-- Homotopic representatives yield the same pullback on continuous
simplicial cohomology with constant coefficients. -/
theorem cohomology_map_eq (M : AddCommGrpCat.{u}) (n : ℕ) :
    (continuousCohomology M n).map f.op = (continuousCohomology M n).map g.op :=
  h.extendMap_eq (simplicialCohomology M n ⋙ AddCommGrpCat.uliftFunctor.{max w t})
    (fun H ↦ congrArg (AddCommGrpCat.uliftFunctor.map)
      (simplicialCohomology_map_eq_of_homotopy M n H))

/-- Homotopic representatives give the same pullback on local systems
up to isomorphism after refinement. -/
theorem systems_map_eq (A : Type s) [Category.{v} A] :
    (systems A).map f.op = (systems A).map g.op := by
  refine h.extendMap_eq (localSystemClasses A ⋙ uliftFunctor.{w}) ?_
  intro P Q a b H
  refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  obtain ⟨L, he⟩ := Quotient.exists_rep (s := isIsomorphicSetoid (LocalSystem Q A)) z.down
  obtain ⟨z⟩ := z
  change Quotient.mk _ L = z at he
  subst z
  exact congrArg ULift.up (Quotient.sound (s := isIsomorphicSetoid (LocalSystem P A))
    (a := L.pullback a) (b := L.pullback b) ⟨L.pullbackIsoOfHomotopy H⟩)

end HomotopicRepresentatives

end EtaleHomotopy.ProSSet
