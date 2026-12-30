/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.MarkedNeighborhood

/-!
# Total degeneracies and marked components

The image of the totally degenerate simplices is preserved by every
simplicial operator. On a marked component, such a simplex is determined
by its first vertex.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X T : Scheme.{u}} {m n : ℕ}

namespace EtaleDiagram

variable (U : EtaleDiagram X allDegrees)

/-- Send a vertex to the totally degenerate simplex on it. -/
def totalDegeneracy (n : ℕ) : U.obj 0 trivial ⟶ U.obj n trivial :=
  U.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) trivial trivial

/-- The first vertex of a simplex. -/
def firstVertex (n : ℕ) : U.obj n trivial ⟶ U.obj 0 trivial :=
  U.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) trivial trivial

@[reassoc]
theorem totalDegeneracy_π (n : ℕ) :
    U.totalDegeneracy n ≫ U.π n trivial = U.π 0 trivial := map_π _ _ _ _

@[reassoc]
theorem totalDegeneracy_map (d : ⦋m⦌ ⟶ ⦋n⦌) :
    U.totalDegeneracy n ≫ U.map d trivial trivial = U.totalDegeneracy m := by
  rw [totalDegeneracy, ← U.map_comp _ _ trivial trivial trivial]
  exact congrArg (fun e => U.map e trivial trivial) (Subsingleton.elim _ _)

@[reassoc]
theorem totalDegeneracy_firstVertex (n : ℕ) :
    U.totalDegeneracy n ≫ U.firstVertex n = 𝟙 _ := by
  rw [firstVertex, totalDegeneracy_map, totalDegeneracy, SimplexCategory.const_eq_id, map_id]

instance (n : ℕ) : Mono (U.totalDegeneracy n) :=
  mono_of_mono_fac (U.totalDegeneracy_firstVertex n)

instance (n : ℕ) : Etale (U.totalDegeneracy n) := by
  have : Etale (U.totalDegeneracy n ≫ U.π n trivial) := by
    rw [totalDegeneracy_π]
    infer_instance
  exact Etale.of_comp _ (U.π n trivial)

end EtaleDiagram

namespace SpecialHypercover

variable {x : T ⟶ X} [IsLocallyNoetherian X] (t : T) (U : SpecialHypercover x)
  (d : ⦋m⦌ ⟶ ⦋n⦌)

/-- The simplicial operators carry marked components to marked components. -/
def markedOperator : (U.markedOpen t n : Scheme.{u}) ⟶ (U.markedOpen t m : Scheme.{u}) :=
  IsOpenImmersion.lift (U.markedOpen t m).ι
    ((U.markedOpen t n).ι ≫ U.cover.map d trivial trivial) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      apply (U.mem_markedOpen_iff t m).mpr
      rw [← U.markedSimplex_map d]
      exact congrArg (schemeComponents.map (U.cover.map d trivial trivial))
        ((U.mem_markedOpen_iff t n).mp z.property))

@[reassoc]
theorem markedOperator_ι :
    U.markedOperator t d ≫ (U.markedOpen t m).ι =
      (U.markedOpen t n).ι ≫ U.cover.map d trivial trivial :=
  IsOpenImmersion.lift_fac _ _ _

end SpecialHypercover

end EtaleHomotopy
