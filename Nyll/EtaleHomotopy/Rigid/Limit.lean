/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.Family
public import Nyll.EtaleHomotopy.Rigid.FiniteLimits
public import Mathlib.AlgebraicGeometry.Morphisms.LocalIso

/-!
# Rigid limits of finite diagrams

Isaksen, *Étale Realization on the A¹-Homotopy Theory of Schemes*,
Lemmas 5.7 and 5.9 and Definition 5.8. Distinguished lifts assemble into
a lift on ordinary limits. Rigidification takes a copy of the component
through each such lift.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace EtaleHomotopy

/-- A rigidification is a local isomorphism, even if some target components
are selected more than once. -/
theorem RigidCover.IsRigidification.isLocalIso {P : PointFamily.{u}}
    {U V X : Scheme.{u}} [IsLocallyNoetherian X] {r : U ⟶ X} {p : V ⟶ X}
    {l : ∀ {i : P.ι}, (P.spec i ⟶ X) → (P.spec i ⟶ V)}
    {a : RigidCover P r} {g : U ⟶ V} (h : RigidCover.IsRigidification p l a g) :
    IsLocalIso g := by
  constructor
  intro u
  obtain ⟨x, hx⟩ := a.bijective.surjective (ConnectedComponents.mk u)
  exact ⟨a.component x, ConnectedComponents.coe_eq_coe'.mp hx.symm, h.open_immersion x⟩

/-- A diagram of separated étale maps with a rigid covering at every
object and rigid maps along its arrows. -/
structure RigidCoverDiagram (P : PointFamily.{u}) {J : Type v} [SmallCategory J]
    {U X : J ⥤ Scheme.{u}} (p : U ⟶ X) where
  /-- The chosen rigid covers. -/
  cover : ∀ j, RigidCover P (p.app j)
  /-- All transitions preserve the chosen lifts. -/
  isHom : ∀ {i j : J} (f : i ⟶ j), (cover i).IsHom (cover j) (X.map f) (U.map f)

namespace RigidCoverDiagram

variable {P : PointFamily.{u}} {J : Type v} [SmallCategory J]
  {U X : J ⥤ Scheme.{u}} {p : U ⟶ X}
  [HasLimit U] [HasLimit X]

/-- The lifted geometric point of the ordinary limit. -/
def limitLift (a : RigidCoverDiagram P p) {i : P.ι} (x : P.spec i ⟶ limit X) :
    P.spec i ⟶ limit U :=
  limit.lift U
    { pt := P.spec i
      π :=
        { app := fun j => (a.cover j).lift (x ≫ limit.π X j)
          naturality := by
            intro j k f
            simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp]
            rw [(a.isHom f).lift_comp, Category.assoc, limit.w] } }

/-- Projection of the ordinary limit lift to a term of the diagram. -/
@[reassoc (attr := simp)]
theorem limitLift_π (a : RigidCoverDiagram P p) {i : P.ι} (x : P.spec i ⟶ limit X) (j : J) :
    a.limitLift x ≫ limit.π U j = (a.cover j).lift (x ≫ limit.π X j) :=
  limit.lift_π _ _

/-- The distinguished lift is a section on marked points. -/
@[reassoc (attr := simp)]
theorem limitLift_limMap (a : RigidCoverDiagram P p) {i : P.ι} (x : P.spec i ⟶ limit X) :
    a.limitLift x ≫ limMap p = x := by
  apply limit.hom_ext
  intro j
  rw [Category.assoc, limMap_π, a.limitLift_π_assoc, RigidCover.lift_comp]

/-- Isaksen, Lemma 5.7. The ordinary limit of a diagram of rigid maps
is surjective when the chosen point family covers the limit base. -/
theorem surjective_limMap (a : RigidCoverDiagram P p) (h : P.Covers (limit X)) :
    Surjective (limMap p) := by
  constructor
  intro y
  obtain ⟨x, rfl⟩ := h y
  refine ⟨a.limitLift x.2 (P.pt x.1), ?_⟩
  rw [← Scheme.Hom.comp_apply, a.limitLift_limMap]
  rfl

/-- If the diagram is nonempty, the projections separate the component
labels selected by the ordinary limit lift. -/
theorem limitLift_components_injective [Nonempty J] (a : RigidCoverDiagram P p) :
    Function.Injective (fun x : P.Point (limit X) =>
      ConnectedComponents.mk (a.limitLift x.2 (P.pt x.1))) := by
  rintro ⟨m, x⟩ ⟨n, y⟩ h
  have he (j : J) := (a.cover j).map_eq_of_component_eq (limit.π X j) (limit.π U j)
    a.limitLift (fun z => a.limitLift_π z j) (x := ⟨m, x⟩) (y := ⟨n, y⟩) h
  obtain ⟨j⟩ := ‹Nonempty J›
  have hmn : m = n := congrArg Sigma.fst (he j)
  subst n
  have hxy : x = y := limit.hom_ext (fun i => eq_of_heq (Sigma.mk.inj (he i)).2)
  rw [hxy]

variable [IsLocallyNoetherian (limit X)]

/-- A rigid limit is a rigidification of the ordinary limit arrow using
the canonical lift on geometric points. -/
structure IsRigidLimit (a : RigidCoverDiagram P p)
    {W : Scheme.{u}} {r : W ⟶ limit X} (c : RigidCover P r) (g : W ⟶ limit U) : Prop where
  /-- Each component is exactly a copy of the one through the specified limit point. -/
  rigidification : RigidCover.IsRigidification (limMap p) a.limitLift c g

/-- Isaksen, Lemma 5.9. A finite diagram admits a rigid limit whenever
its base limit is locally noetherian. -/
theorem exists_rigidLimit [FinCategory J] (a : RigidCoverDiagram P p) :
    ∃ (W : Scheme.{u}) (r : W ⟶ limit X) (c : RigidCover P r) (g : W ⟶ limit U),
      a.IsRigidLimit c g := by
  have := etale_limMap p (fun j => (a.cover j).etale)
  have := isSeparated_limMap p (fun j => (a.cover j).separated)
  obtain ⟨W, r, c, g, h⟩ := RigidCover.exists_rigidification (P := P)
    (limMap p) a.limitLift a.limitLift_limMap
  exact ⟨W, r, c, g, ⟨h⟩⟩

namespace IsRigidLimit

variable {a : RigidCoverDiagram P p} {W : Scheme.{u}} {r : W ⟶ limit X}
  {c : RigidCover P r} {g : W ⟶ limit U}

/-- Each projection of the rigid limit is a rigid covering map. -/
theorem proj (h : a.IsRigidLimit c g) (j : J) :
    c.IsHom (a.cover j) (limit.π X j) (g ≫ limit.π U j) := by
  constructor
  · rw [Category.assoc, ← limMap_π, ← Category.assoc, h.rigidification.comm]
  · intro i x
    rw [← Category.assoc, h.rigidification.lift_comp, a.limitLift_π]

/-- A nonempty finite diagram selects a clopen subscheme of the ordinary limit. -/
theorem clopen [FinCategory J] [Nonempty J] (h : a.IsRigidLimit c g) :
    IsOpenImmersion g ∧ IsClosedImmersion g := by
  have := etale_limMap p (fun j => (a.cover j).etale)
  have := LocallyOfFiniteType.isLocallyNoetherian (limMap p)
  exact ⟨h.rigidification.isOpenImmersion a.limitLift_components_injective,
    h.rigidification.isClosedImmersion a.limitLift_components_injective⟩

end IsRigidLimit

end RigidCoverDiagram

end EtaleHomotopy
