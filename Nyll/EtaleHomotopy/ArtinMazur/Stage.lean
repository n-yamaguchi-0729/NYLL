/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.ArtinMazur.Type

/-!
# Representatives of maps to an Artin–Mazur stage

Pulling back the target hypercover gives a representative over any base
map. Common refinement followed by the special homotopy equalizer proves
independence, including for representatives over a nonidentity map.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y Z : Scheme.{u}} {U W : Hypercover X} {V : Hypercover Y}
  {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Hypercover

/-- The constant map of constant hypercovers attached to a scheme map. -/
def constMap (f : X ⟶ Y) : (const X).Hom (const Y) f where
  app _ _ := f
  w _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  naturality _ _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- Base change of an ordinary hypercover along any morphism of schemes. -/
def pull (f : X ⟶ Y) (V : Hypercover Y) : Hypercover X :=
  fiberProduct (constMap f) V.toBase V.isSpecial_toBase

/-- The projection of the base change. -/
def pullMap (f : X ⟶ Y) (V : Hypercover Y) : (pull f V).Hom V f :=
  EtaleDiagram.fiberSnd (constMap f) V.toBase

/-- Each level is a pullback of schemes. -/
theorem isPullback_pullMap (f : X ⟶ Y) (V : Hypercover Y) (n : ℕ) :
    IsPullback ((pull f V).π n trivial) ((pullMap f V).app n trivial)
      f (V.π n trivial) := by
  have e := EtaleDiagram.isPullback_fiber (constMap f) V.toBase n trivial
  change IsPullback (_ ≫ 𝟙 X) _ _ _
  erw [Category.comp_id]
  exact e

end Hypercover

namespace EtaleDiagram.Hom

variable {A : EtaleDiagram X allDegrees} {B : EtaleDiagram Y allDegrees}
  {C : EtaleDiagram Z allDegrees}

/-- The map of homotopy types of connected components. -/
def hoMap (φ : A.Hom B f) :
    simplicialHomotopyType.obj (components.obj A.simplicial) ⟶
      simplicialHomotopyType.obj (components.obj B.simplicial) :=
  simplicialHomotopyType.map (components.map φ.simplicial)

theorem hoMap_comp (φ : A.Hom B f) (ψ : B.Hom C g) :
    (φ.comp ψ).hoMap = φ.hoMap ≫ ψ.hoMap :=
  (components ⋙ simplicialHomotopyType).map_comp φ.simplicial ψ.simplicial

theorem hoMap_changeBase (φ : A.Hom B f) {f' : X ⟶ Y} (e : f = f') :
    (φ.changeBase e).hoMap = φ.hoMap := rfl

end EtaleDiagram.Hom

namespace Hypercover

/-- A map over any fixed base map represents a class of maps to one target stage. -/
def stage (φ : U.Hom V f) : (artinMazurType X).To ((HR.diagram Y).obj (HR.obj V)) :=
  (artinMazurType X).stage (HR.obj U) φ.hoMap

theorem stage_refine (i : W.Hom U (𝟙 X)) (φ : U.Hom V f) : stage (i.comp φ) = stage φ := by
  unfold stage
  rw [EtaleDiagram.Hom.hoMap_comp]
  exact (artinMazurType X).stage_refine (HR.map i) φ.hoMap

theorem stage_eq_same (φ ψ : U.Hom V f) : stage φ = stage ψ := by
  obtain ⟨H, i, _, ⟨K⟩⟩ := exists_special_homotopy_equalizer φ ψ
  rw [← stage_refine i φ, ← stage_refine i ψ]
  exact congrArg ((artinMazurType X).stage (HR.obj H))
    (simplicialHomotopyType_map_eq_of_homotopy K.components)

theorem stage_eq (φ : U.Hom V f) (ψ : W.Hom V f) : stage φ = stage ψ :=
  (stage_refine (fst U W) φ).symm.trans ((stage_eq_same ((fst U W).comp φ)
    ((snd U W).comp ψ)).trans (stage_refine (snd U W) ψ))

end Hypercover

end EtaleHomotopy
