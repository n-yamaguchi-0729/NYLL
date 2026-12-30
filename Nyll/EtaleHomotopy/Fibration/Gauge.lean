/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Pointed
public import Nyll.EtaleHomotopy.Fibration.FrameComparison
public import Nyll.EtaleHomotopy.Components.Hypercover
public import Nyll.EtaleHomotopy.Hypercover.Index

/-!
# Pointed gauge transformations and equivariant isomorphisms

The diagonal cocycles of two normalized frames on a hypercover
are gauge equivalent exactly when the underlying pointed principal
fibrations are isomorphic. The proof uses the vertical and horizontal
edge restrictions to descend the comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedFibration

open Labels PrincipalDescent

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {P Q : PointedFibration G x} {U : SimplicialHypercover X}
  {u : T ⟶ U.diagonal _⦋0⦌}

/-- An isomorphism of descent data preserving the lift extends to an
isomorphism of pointed principal fibrations. -/
theorem isomorphic_of_descent (φ : PrincipalDescent.Hom P.descent Q.descent)
    (h : P.point ≫ φ.e.hom = Q.point) : P.Isomorphic Q := by
  refine ⟨PrincipalFibration.liftIso φ, ?_⟩
  change P.point ≫ PrincipalFibration.liftAt φ (op ⦋0⦌) = Q.point
  rw [PrincipalFibration.liftAt_zero]
  exact h

namespace Frame

variable (C : P.Frame U u) (B : Q.Frame U u)

theorem isomorphic_of_word_eq (h : C.word = B.word) : P.Isomorphic Q := by
  obtain ⟨φ, hφ⟩ := C.toFrame.exists_hom B.toFrame h
  apply isomorphic_of_descent φ
  erw [← C.point, Category.assoc, hφ, B.point]

theorem gauge_of_isomorphic (t : T) (h : P.Isomorphic Q) :
    C.cocycle.Gauge B.cocycle (ConnectedComponents.mk (u t)) := by
  obtain ⟨φ, hφ⟩ := h
  let e : PrincipalDescent.Hom P.descent Q.descent :=
    P.toPrincipalFibration.descentMap (Q := Q.toPrincipalFibration) φ
  obtain ⟨a, ha⟩ := B.trivializes.transitive (C.s ≫ e.e.hom)
    (by rw [Category.assoc, e.over, C.over])
  have hu : pull u a = 1 := by
    apply Q.descent.principal.free (u ≫ B.s)
    rw [← RightSpace.comp_shift, ha, RightSpace.shift_one, ← Category.assoc, C.point, B.point]
    exact hφ
  refine ⟨onComponents a, congrArg (fun z : Labels T G => z t) hu, ?_⟩
  intro z
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe z
  exact congrArg (fun z : Labels (U.diagonal _⦋1⦌) G => z y)
    (C.toFrame.gauge_equation B.toFrame e ha)

variable [LocallyNoetherianLevels X] [PreconnectedSpace T]

theorem isomorphic_of_gauge (t : T)
    (h : C.cocycle.Gauge B.cocycle (ConnectedComponents.mk (u t))) : P.Isomorphic Q := by
  have := LocallyNoetherianLevels.level (X := X) (op ⦋0⦌)
  have := LocallyOfFiniteType.isLocallyNoetherian (U.augmentation.app (op ⦋0⦌))
  obtain ⟨a, ha, he⟩ := h
  let b : Labels (U.diagonal _⦋0⦌) G := ofComponents a
  have hp : pull u b = 1 :=
    LocallyConstant.ext fun v => ((pull u b).apply_eq_of_preconnectedSpace v t).trans ha
  let B' : Q.Frame U u :=
    ⟨B.toFrame.change b, by
      change u ≫ Q.descent.shift B.s b = Q.point
      erw [RightSpace.comp_shift, hp, RightSpace.shift_one, B.point]⟩
  have hc : B.word * pull (U.diagonal.δ 1) b = pull (U.diagonal.δ 0) b * C.word :=
    LocallyConstant.ext fun z => he (ConnectedComponents.mk z)
  apply C.isomorphic_of_word_eq B'
  change C.word = (B.toFrame.change b).word
  rw [PrincipalDescent.Frame.word_change, mul_assoc, eq_inv_mul_iff_mul_eq, hc]

/-- Pointed gauge equivalence on the components of the diagonal detects
isomorphism of the pointed principal fibrations. -/
theorem gauge_iff (t : T) :
    C.cocycle.Gauge B.cocycle (ConnectedComponents.mk (u t)) ↔ P.Isomorphic Q :=
  ⟨C.isomorphic_of_gauge B t, C.gauge_of_isomorphic B t⟩

end Frame

end EtaleHomotopy.PointedFibration
