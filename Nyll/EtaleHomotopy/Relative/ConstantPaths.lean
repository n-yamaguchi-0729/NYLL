/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.SpecialEqualizer

/-!
# Constant paths of augmented étale diagrams

The constant path on each simplex is compatible with all simplicial
operators and with the previously specified path at the marked vertex.
This section of the path object will keep the target fixed in equalizers.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X T : Scheme.{u}} {x : T ⟶ X}

namespace EtaleDiagram

variable (U : EtaleDiagram X allDegrees)

/-- The prism over the universal simplex, constant in the time direction. -/
def constantPrism (n : ℕ) : prism n ⟶ U.sections (U.π n trivial) where
  app _ := TypeCat.ofHom fun z =>
    ⟨U.map (SSet.stdSimplex.objEquiv z.1) trivial trivial, U.map_π _ _ _⟩
  naturality {_ _} a := ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (U.map_comp a.unop (SSet.stdSimplex.objEquiv z.1) trivial trivial trivial)

/-- Restricting a constant path to a face and evaluating returns the original face. -/
@[reassoc]
theorem constantPrism_eval {m n : ℕ} (b : ⦋m⦌ ⟶ ⦋n⦌) (a : ⦋m⦌ ⟶ ⦋1⦌) :
    U.pathLift (U.π n trivial) (U.constantPrism n) ≫
      U.path.map b trivial trivial ≫ U.pathEval m a = U.map b trivial trivial :=
  U.pathLift_eval _ _ b a

/-- The constant path section. -/
def constantPaths : U.Hom U.path (𝟙 X) where
  app n _ := U.pathLift (U.π n trivial) (U.constantPrism n)
  w _ _ := by rw [pathLift_π, Category.comp_id]
  naturality b _ _ := by
    apply U.path_ext
    · rw [Category.assoc, Category.assoc, pathLift_π, map_π, map_π, pathLift_π]
    intro l c d
    rw [Category.assoc, constantPrism_eval, Category.assoc, ← Category.assoc (U.path.map _ _ _),
      ← U.path.map_comp, constantPrism_eval, U.map_comp _ _ trivial trivial trivial]

/-- All evaluations of a constant path are the identity. -/
@[reassoc]
theorem constantPaths_eval (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌) :
    U.constantPaths.app n trivial ≫ U.pathEval n a = 𝟙 _ := by
  have h := U.constantPrism_eval (𝟙 ⦋n⦌) a
  rw [U.path.map_id, Category.id_comp, U.map_id] at h
  exact h

/-- Both endpoints of a constant path are the identity. -/
@[reassoc]
theorem constantPaths_endpoint (e : Fin 2) (n : ℕ) :
    U.constantPaths.app n trivial ≫ (U.endpoint e).app n trivial = 𝟙 _ :=
  U.constantPaths_eval n (SimplexCategory.const _ _ e)

end EtaleDiagram

namespace SpecialHypercover

/-- Constant paths on the marked vertex agree with its prescribed lift. -/
theorem constantPaths_lift (U : SpecialHypercover x) :
    U.lift ≫ U.cover.constantPaths.app 0 trivial = U.constantPath := by
  apply U.cover.path_ext
  · rw [Category.assoc, EtaleDiagram.Hom.w, Category.comp_id, U.over, constantPath,
      EtaleDiagram.pathLift_π]
  intro n b d
  obtain rfl : b = SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 := Subsingleton.elim _ _
  rw [Category.assoc, U.constantPath_eval, ← EtaleDiagram.Hom.naturality_assoc,
    EtaleDiagram.constantPaths_eval, Category.comp_id]
  rfl

end SpecialHypercover

end EtaleHomotopy
