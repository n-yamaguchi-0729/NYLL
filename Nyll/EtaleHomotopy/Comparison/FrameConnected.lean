/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameParts
public import Nyll.EtaleHomotopy.Comparison.FrameSystem
public import Nyll.EtaleHomotopy.Components.Hypercover

/-!
# A common model for the vertex trivializations

The two ends of a diagonal edge have isomorphic models, by comparison
on the edge component itself. Connectedness of the simplicial scheme
propagates this identification to all vertex components.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleFrame

open EtaleOpen SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  (U : SimplicialHypercover X) {C : Type*} [Category* C] {F : Sheaf (etaleTopology X) C}
  (A : ConnectedComponents U.vertexOpen.left → C)
  (e : ∀ x, EtaleFrame F.obj (U.vertexOpen.part x) (A x))

include e in
/-- The diagonal edge yields an identification of the two vertex models. -/
theorem partModelIso_edge {x y : (components.obj U.diagonal) _⦋0⦌}
    (b : (components.obj U.diagonal).Edge x y) : Nonempty (A x ≅ A y) := by
  let W := U.diagonalOpen (op ⦋1⦌)
  let z : ConnectedComponents W.left := b.edge
  let p : W ⟶ U.vertexOpen := ((diagonalOpens X).obj U).δ (1 : Fin 2)
  let q : W ⟶ U.vertexOpen := ((diagonalOpens X).obj U).δ (0 : Fin 2)
  have h : schemeComponents.map p.left z = x := b.src_eq
  have k : schemeComponents.map q.left z = y := b.tgt_eq
  exact ⟨(e x).transition (e y) (partMap p h) (partMap q k)
    (Classical.choice (inferInstance : Nonempty (ConnectedComponents (W.part z).left)))⟩

variable [(components.obj X).IsConnected]

/-- The diagonal of a hypercover of a connected scheme is connected
after taking levelwise components. -/
theorem connected_diagonal : (components.obj U.diagonal).IsConnected := by
  have : IsLocallyNoetherian (X _⦋0⦌) := LocallyNoetherianLevels.level (X := X) (op ⦋0⦌)
  refine (SSet.isConnected_iff _).mpr ⟨⟨fun x y ↦ ?_⟩, ?_⟩
  · exact U.bijective_mapπ₀_augmentation.injective (Subsingleton.elim _ _)
  · exact (SSet.π₀.nonempty_iff _).mp ⟨U.π₀Iso.inv (Classical.choice inferInstance)⟩

include e in
/-- Connectedness identifies all vertex models up to isomorphism. -/
theorem partModelIso (x y : ConnectedComponents U.vertexOpen.left) :
    Nonempty (A x ≅ A y) := by
  let c (t : (components.obj U.diagonal) _⦋0⦌) := Quotient.mk (isIsomorphicSetoid C) (A t)
  let g := SSet.π₀.lift c (fun _ _ b ↦ Quotient.sound (partModelIso_edge U A e b))
  have := connected_diagonal U
  let X' := components.obj U.diagonal
  have h := congrArg g (Subsingleton.elim (SSet.π₀.mk (X := X') x) (SSet.π₀.mk (X := X') y))
  dsimp only [g] at h
  erw [SSet.π₀.lift_mk, SSet.π₀.lift_mk] at h
  exact Quotient.exact (s := isIsomorphicSetoid C) (a := A x) (b := A y) h

/-- A sheaf trivialized on all individual vertex components admits a
single trivialization on the entire vertex open. -/
theorem exists_vertexFrame
    (h : ∀ x, ∃ B, Nonempty (EtaleFrame F.obj (U.vertexOpen.part x) B)) :
    ∃ B, Nonempty (EtaleFrame F.obj U.vertexOpen B) := by
  choose B b using h
  let d (x : ConnectedComponents U.vertexOpen.left) := (b x).some
  have := connected_diagonal U
  obtain ⟨y⟩ := (inferInstance : Nonempty ((components.obj U.diagonal) _⦋0⦌))
  exact ⟨B y, ⟨ofParts (fun x ↦ (d x).changeFiber (partModelIso U B d x y).some)⟩⟩

end EtaleHomotopy.EtaleFrame
