/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.PointedObstruction
public import Nyll.EtaleHomotopy.Finiteness.EdgeObstruction
public import Nyll.EtaleHomotopy.Fibration.RigidLift

/-!
# The obstruction over a connected pointed noetherian simplicial scheme

For every geometric test field one may take the simplicial scheme of
binary words over its spectrum and mark the zero word. The test family
sees every point of every degree. This gives a connected pointed
counterexample within the same category used to define the pointed
étale topological type.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- For a connected scheme the labels recover the components of its copies. -/
theorem DiscreteCover.labels_bijective (S : Scheme.{u}) [ConnectedSpace S]
    (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((labels S K).app n) := by
  let e := Copies.componentEquiv S (K.obj n)
  constructor
  · intro a b h
    exact e.symm.injective (Prod.ext (Subsingleton.elim _ _) h)
  · intro y
    obtain ⟨s⟩ := (inferInstance : Nonempty S)
    exact ⟨e (ConnectedComponents.mk s, y), congrArg Prod.snd (e.symm_apply_apply _)⟩

namespace Parity

open DiscreteCover

/-- A binary edge with prescribed endpoints. -/
def binaryEdge (x y : binary.{u} _⦋0⦌) : binary.{u} _⦋1⦌ :=
  ⟨fun i => if i = 0 then x.down 0 else y.down 0⟩

theorem binaryEdge_start (x y : binary.{u} _⦋0⦌) :
    binary.map (SimplexCategory.δ (1 : Fin 2)).op (binaryEdge x y) = x := by
  apply ULift.ext
  funext i
  rw [Fin.eq_zero i]
  rfl

theorem binaryEdge_finish (x y : binary.{u} _⦋0⦌) :
    binary.map (SimplexCategory.δ (0 : Fin 2)).op (binaryEdge x y) = y := by
  apply ULift.ext
  funext i
  rw [Fin.eq_zero i]
  rfl

/-- All vertices of the binary simplicial scheme are joined by edges. -/
theorem base_connected (S : Scheme.{u}) [ConnectedSpace S] :
    (components.obj (base S)).IsConnected := by
  let q := labels S binary
  have h := labels_bijective S binary (op ⦋0⦌)
  refine (SSet.isConnected_iff _).mpr ⟨⟨fun x y => ?_⟩, ?_⟩
  · obtain ⟨a, rfl⟩ := x.mk_surjective
    obtain ⟨b, rfl⟩ := y.mk_surjective
    obtain ⟨e, he⟩ := (labels_bijective S binary (op ⦋1⦌)).surjective
      (binaryEdge (q.app _ a) (q.app _ b))
    refine SSet.π₀.sound (SSet.Edge.mk e (h.injective ?_) (h.injective ?_))
    · exact (ConcreteCategory.congr_hom (q.naturality (SimplexCategory.δ (1 : Fin 2)).op) e).trans
        ((congrArg (binary.map (SimplexCategory.δ (1 : Fin 2)).op) he).trans
          (binaryEdge_start _ _))
    · exact (ConcreteCategory.congr_hom (q.naturality (SimplexCategory.δ (0 : Fin 2)).op) e).trans
        ((congrArg (binary.map (SimplexCategory.δ (0 : Fin 2)).op) he).trans
          (binaryEdge_finish _ _))
  · obtain ⟨v, _⟩ := h.surjective (alternating 0)
    exact ⟨v⟩

variable (P : PointFamily.{u}) (i : P.ι)

/-- The geometric family sees the whole example over its chosen field. -/
theorem covers_base (n : SimplexCategoryᵒᵖ) : P.Covers ((base (P.spec i)).obj n) := by
  have h : P.Covers (P.spec i) :=
    fun x => ⟨⟨i, 𝟙 _⟩, Subsingleton.elim _ x⟩
  exact Copies.covers h (binary.obj n)

/-- The binary scheme with the zero word as a geometric basepoint. -/
def pointedBase : PointedBase P i :=
  let X : P.Base := ⟨base (P.spec i),
    (base_noetherian (P.spec i)).locallyNoetherian, covers_base P i⟩
  StructuredArrow.mk (Y := X) (Copies.ι (P.spec i) (alternating 0))

/-- Even among connected pointed noetherian bases the inclusion of
pointed noetherian hypercovers can fail to be initial. -/
theorem connected_pointed_counterexample :
    ∃ X : PointedBase P i, NoetherianLevels X.right.obj ∧
      (components.obj X.right.obj).IsConnected ∧
      ¬ (noetherianPointedHypercover X.basePoint).ι.Initial :=
  ⟨pointedBase P i, base_noetherian (P.spec i), base_connected (P.spec i),
    not_initial_pointed (S := P.spec i) (pointedBase P i).basePoint⟩

end Parity

end EtaleHomotopy
