/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.FramedClasses
public import Nyll.EtaleHomotopy.Fibration.PointedHomotopy

/-!
# Vertex coverings and pointed frames

The covering hypothesis of Friedlander, Corollary 5.7, asks that any
étale covering of the base vertices be refined by the diagonal vertices
of some stage. In particular every pointed principal fibration admits
a normalized frame at one of these stages.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u w

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}} {x : T ⟶ X _⦋0⦌}
  {I : Type w} {A : I → PointedHypercover x}

namespace PointedHypercover

/-- The vertex covering condition on a family of pointed hypercovers. -/
def CoversVertices (A : I → PointedHypercover x) : Prop :=
  ∀ {V : Scheme.{u}} (p : V ⟶ X _⦋0⦌) [Etale p] [Surjective p],
    ∃ i, ∃ a : (A i).cover.diagonal _⦋0⦌ ⟶ V,
      a ≫ p = (A i).cover.augmentation.app (op ⦋0⦌)

/-- Enlarging the family of pointed hypercovers preserves the covering condition. -/
theorem CoversVertices.of_comp {J : Type*} (B : J → PointedHypercover x) (f : I → J)
    (h : CoversVertices (B ∘ f)) : CoversVertices B := by
  intro V p _ _
  obtain ⟨i, a, ha⟩ := h p
  exact ⟨f i, a, ha⟩

/-- Every pointed principal fibration becomes trivial at one stage of this family. -/
theorem CoversVertices.exists_trivialOver (h : CoversVertices A) {G : Type u} [Group G]
    (P : PointedFibration G x) :
    ∃ i, P.descent.TrivialOver ((A i).cover.augmentation.app (op ⦋0⦌)) := by
  obtain ⟨V, p, hp, hsurj, s, hs⟩ := P.descent.principal
  obtain ⟨i, a, ha⟩ := h p
  exact ⟨i, a ≫ s, ha ▸ hs.comp a⟩

/-- A normalized frame exists at some stage, with the chosen point unchanged. -/
theorem CoversVertices.exists_frame [PreconnectedSpace T] (h : CoversVertices A)
    {G : Type u} [Group G] (P : PointedFibration G x) (t : T) :
    ∃ i, Nonempty (P.Frame (A i).cover (A i).lift) := by
  obtain ⟨i, hi⟩ := h.exists_trivialOver P
  exact ⟨i, P.exists_frame _ _ (A i).over hi t⟩

end PointedHypercover

end EtaleHomotopy
