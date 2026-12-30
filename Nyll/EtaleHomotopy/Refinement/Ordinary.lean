/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Refinement.Index
public import Nyll.EtaleHomotopy.Refinement.Glue
public import Nyll.EtaleHomotopy.Hypercover.HomotopyEqualizer
public import Nyll.EtaleHomotopy.Hypercover.Whiskering

/-!
# Cofinal rigid refinements over a scheme

The two constructions of Friedlander, Proposition 4.5. The second one
keeps the map to a fixed rigid hypercover rigid, even though the
intermediate special refinement need not preserve any markings.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Refinement

variable {P : PointFamily.{u}} {X Y : Scheme.{u}} [IsLocallyNoetherian X]

/-- A hypercover admits a rigid refinement, even over a prescribed map of bases. -/
theorem Hypercover.exists_rigid_refinement (P : PointFamily.{u}) (V : Hypercover Y)
    (f : X ⟶ Y) : ∃ U : RigidIndex P X, Nonempty (U.val.toEtaleDiagram.Hom V.toEtaleDiagram f) := by
  obtain ⟨U, hu, φ, _⟩ := (Marking.unrestricted P V).exists_refinement f
  exact ⟨⟨U, hu⟩, ⟨φ⟩⟩

/-- A special map to a rigid hypercover admits a rigid refinement whose composite
is a rigid morphism. -/
theorem EtaleDiagram.Hom.IsSpecial.exists_rigid_refinement {R : RigidIndex P X}
    {V : EtaleDiagram X allDegrees} {h : V.Hom R.val.toEtaleDiagram (𝟙 X)} (hs : h.IsSpecial) :
    ∃ (U : RigidIndex P X) (i : U ⟶ R) (φ : U.val.toEtaleDiagram.Hom V (𝟙 X)),
      (RigidIndex.overId i).toHom = (φ.comp h).changeBase (Category.id_comp _) := by
  obtain ⟨U, hu, φ, e⟩ := (Marking.ofSpecial h hs R.pointed).exists_refinement (𝟙 X)
  exact ⟨⟨U, hu⟩,
    ⟨(Marking.rigidComposite φ h hs R.pointed e).changeBase (Category.id_comp _)⟩, φ, rfl⟩

namespace RigidIndex

/-- The ordinary hypercover underlying a rigid stage. -/
def ordinary (c : P.Covers X) (U : RigidIndex P X) : Hypercover X :=
  RigidHypercover.toHypercover U.val c

/-- Parallel maps to an ordinary hypercover become homotopic on a common rigid refinement. -/
theorem exists_homotopy_refinement (c : P.Covers X) {R : RigidIndex P X} {V : Hypercover Y}
    {f : X ⟶ Y} (φ ψ : (ordinary c R).Hom V f) :
    ∃ (U : RigidIndex P X) (i : U ⟶ R),
      Nonempty (EtaleDiagram.Homotopy ((overId i).toHom.comp φ) ((overId i).toHom.comp ψ)) := by
  obtain ⟨H, h, hs, ⟨K⟩⟩ := Hypercover.exists_special_homotopy_equalizer φ ψ
  obtain ⟨U, i, g, hi⟩ := hs.exists_rigid_refinement (R := R)
  refine ⟨U, i, ⟨?_⟩⟩
  rw [hi]
  have assoc (θ : (ordinary c R).Hom V f) :
      ((g.comp h).changeBase (Category.id_comp _)).comp θ =
        (g.comp (h.comp θ)).changeBase (Category.id_comp (𝟙 X ≫ f)) := by
    apply EtaleDiagram.Hom.ext
    exact funext fun _ => funext fun _ => Category.assoc _ _ _
  erw [assoc φ, assoc ψ]
  exact (K.precomp g).changeBase _

end RigidIndex

end EtaleHomotopy
