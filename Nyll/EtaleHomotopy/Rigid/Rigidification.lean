/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.Pieces

/-!
# Rigidification of a pointed étale morphism

Choose one lift of each geometric point of the base. Take a separate copy
of the connected component through each lift, even if distinct points
choose the same component. This is the construction underlying rigid pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

namespace RigidCover

variable {P : PointFamily.{u}} {U V X : Scheme.{u}} [IsLocallyNoetherian X]
  {r : U ⟶ X}

/-- The map from a rigidification to the chosen étale scheme identifies
each marked summand with the whole component through the specified lift. -/
structure IsRigidification (p : V ⟶ X)
    (l : ∀ {i : P.ι}, (P.spec i ⟶ X) → (P.spec i ⟶ V))
    (a : RigidCover P r) (g : U ⟶ V) : Prop where
  /-- The map lies over the base. -/
  comm : g ≫ p = r
  /-- The map takes marked points to the chosen lifts. -/
  lift_comp : ∀ {i : P.ι} (x : P.spec i ⟶ X), a.lift x ≫ g = l x
  /-- On each marked component it is an open immersion. -/
  open_immersion : ∀ x : P.Point X, IsOpenImmersion ((a.component x).ι ≫ g)
  /-- The image of the marked component is the full target component. -/
  range : ∀ x : P.Point X, Set.range ((a.component x).ι ≫ g) =
    connectedComponent (l x.2 (P.pt x.1))

/-- The isomorphism onto the specified connected component. -/
theorem IsRigidification.component_iso {p : V ⟶ X} [IsLocallyNoetherian V]
    {l : ∀ {i : P.ι}, (P.spec i ⟶ X) → (P.spec i ⟶ V)}
    {a : RigidCover P r} {g : U ⟶ V} (h : IsRigidification p l a g) (x : P.Point X) :
    ∃ e : (a.component x : Scheme.{u}) ≅ (componentOpen (l x.2 (P.pt x.1)) : Scheme.{u}),
      e.hom ≫ (componentOpen (l x.2 (P.pt x.1))).ι = (a.component x).ι ≫ g := by
  have := h.open_immersion x
  have he : Set.range ((a.component x).ι ≫ g) =
      Set.range (componentOpen (l x.2 (P.pt x.1))).ι := by
    rw [Scheme.Opens.range_ι, h.range]
    rfl
  exact ⟨IsOpenImmersion.isoOfRangeEq _ _ he, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ he⟩

/-- A marked étale separated morphism admits a rigidification. -/
theorem exists_rigidification (p : V ⟶ X) [Etale p] [IsSeparated p]
    (l : ∀ {i : P.ι}, (P.spec i ⟶ X) → (P.spec i ⟶ V))
    (hl : ∀ {i : P.ι} (x : P.spec i ⟶ X), l x ≫ p = x) :
    ∃ (W : Scheme.{u}) (q : W ⟶ X) (a : RigidCover P q) (g : W ⟶ V),
      IsRigidification p l a g := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let C (x : P.Point X) := componentOpen (l x.2 (P.pt x.1))
  let A (x : P.Point X) : Scheme.{u} := C x
  let j (x : P.Point X) : A x ⟶ V := (C x).ι
  let f (x : P.Point X) := j x ≫ p
  have hc (x : P.Point X) : ConnectedSpace (A x) := componentOpen_connectedSpace _
  have ho (x : P.Point X) : IsOpenImmersion (j x) := inferInstanceAs (IsOpenImmersion (C x).ι)
  have het (x : P.Point X) : Etale (f x) := inferInstanceAs (Etale (j x ≫ p))
  have hs (x : P.Point X) : IsSeparated (f x) := inferInstanceAs (IsSeparated (j x ≫ p))
  let s (x : P.Point X) : P.spec x.1 ⟶ A x :=
    liftToComponent (l x.2) _ ⟨P.pt x.1, rfl⟩
  have hsj (x : P.Point X) : s x ≫ j x = l x.2 := liftToComponent_ι _ _ _
  have hsf (x : P.Point X) : s x ≫ f x = x.2 := by
    rw [show f x = j x ≫ p from rfl, ← Category.assoc, hsj, hl]
  let a := ofPieces A f s hsf
  let g := Sigma.desc j
  have he (x : P.Point X) : Set.range (a.component x).ι = Set.range (Sigma.ι A x) := by
    rw [Scheme.Opens.range_ι]
    exact (range_sigmaι_eq_component A x (s x (P.pt x.1))).symm
  have hi (x : P.Point X) : (a.component x).ι ≫ g =
      (IsOpenImmersion.isoOfRangeEq _ _ (he x)).hom ≫ j x := by
    conv_lhs => rw [← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (he x)]
    rw [Category.assoc, show g = Sigma.desc j from rfl, Sigma.ι_comp_desc]
  refine ⟨∐ A, Sigma.desc f, a, g, ?_, ?_, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro i
    rw [← Category.assoc, show g = Sigma.desc j from rfl, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  · intro i x
    change (s ⟨i, x⟩ ≫ Sigma.ι A ⟨i, x⟩) ≫ Sigma.desc j = _
    rw [Category.assoc, Sigma.ι_comp_desc, hsj]
  · intro x
    rw [hi]
    infer_instance
  · intro x
    rw [hi]
    exact ((IsOpenImmersion.isoOfRangeEq _ _ (he x)).hom.surjective.range_comp (j x)).trans
      (Scheme.Opens.range_ι (C x))

end RigidCover

end EtaleHomotopy
