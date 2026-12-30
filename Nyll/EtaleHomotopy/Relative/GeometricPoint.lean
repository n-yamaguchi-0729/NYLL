/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.BaseChange
public import Nyll.EtaleHomotopy.Relative.Homotopy

/-!
# The distinguished section of a pulled-back target hypercover

Let the fiber be taken over the image of a marked point. The degenerate
simplices on the target marking give a map from the constant hypercover
of this fiber to the target hypercover pulled back to the source base.
Every level of this section fits into a pullback square.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace SpecialHypercover

variable (U : SpecialHypercover x)

@[reassoc]
theorem markedSimplex_π (n : ℕ) : U.markedSimplex n ≫ U.cover.π n trivial = x := by
  rw [markedSimplex, Category.assoc, EtaleDiagram.map_π, U.over]

@[reassoc]
theorem markedSimplex_map {m n : ℕ} (d : ⦋m⦌ ⟶ ⦋n⦌) :
    U.markedSimplex n ≫ U.cover.map d trivial trivial = U.markedSimplex m := by
  rw [markedSimplex, markedSimplex, Category.assoc,
    ← U.cover.map_comp d _ trivial trivial trivial]
  exact congrArg (fun a : ⦋m⦌ ⟶ ⦋0⦌ => U.lift ≫ U.cover.map a trivial trivial)
    (Subsingleton.elim _ _)

theorem markedSimplex_zero : U.markedSimplex 0 = U.lift := by
  have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [markedSimplex, e, U.cover.map_id, Category.comp_id]

end SpecialHypercover

namespace RelativeHypercover

variable (x f)

/-- The scheme-theoretic fiber over the image of the marking. -/
abbrev fiberBase : Scheme.{u} := pullback f (x ≫ f)

/-- The map from the fiber to the source. -/
abbrev fiberIncl : fiberBase x f ⟶ X := pullback.fst f (x ≫ f)

/-- The structure morphism of the fiber over the test scheme. -/
abbrev fiberProj : fiberBase x f ⟶ T := pullback.snd f (x ≫ f)

/-- The marked point of the fiber. -/
def fiberPoint : T ⟶ fiberBase x f :=
  pullback.lift x (𝟙 T) (Category.id_comp (x ≫ f)).symm

@[reassoc]
theorem fiberPoint_incl : fiberPoint x f ≫ fiberIncl x f = x :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem fiberPoint_proj : fiberPoint x f ≫ fiberProj x f = 𝟙 T :=
  pullback.lift_snd _ _ _

variable (V : SpecialHypercover (x ≫ f))

/-- The constant hypercover of the fiber maps to the marked simplices of
the target hypercover. -/
def toMark : (Hypercover.const (fiberBase x f)).Hom V.cover (fiberIncl x f ≫ f) where
  app n _ := fiberProj x f ≫ V.markedSimplex n
  w n _ := by
    change (fiberProj x f ≫ V.markedSimplex n) ≫ V.cover.π n trivial =
      𝟙 (fiberBase x f) ≫ fiberIncl x f ≫ f
    rw [Category.assoc, V.markedSimplex_π]
    exact pullback.condition.symm.trans (Category.id_comp _).symm
  naturality {m n} d hm hn := by
    change 𝟙 (fiberBase x f) ≫ fiberProj x f ≫ V.markedSimplex m =
      (fiberProj x f ≫ V.markedSimplex n) ≫ V.cover.map d hm hn
    rw [Category.id_comp, Category.assoc, V.markedSimplex_map]

/-- The same map, valued in the pullback of the target over the source. -/
def toPullMark :
    (Hypercover.const (fiberBase x f)).Hom (Hypercover.pull f V.cover) (fiberIncl x f) :=
  EtaleDiagram.fiberLift (Hypercover.constMap f) V.cover.toBase
    (Hypercover.constMap (fiberIncl x f)) (toMark x f V)
    (fun n hn => by
      change fiberIncl x f ≫ f = (fiberProj x f ≫ V.markedSimplex n) ≫ V.cover.π n hn
      rw [Category.assoc, V.markedSimplex_π]
      exact pullback.condition)

@[reassoc]
theorem toPullMark_π (n : ℕ) :
    (toPullMark x f V).app n trivial ≫ (Hypercover.pull f V.cover).π n trivial = fiberIncl x f :=
  ((toPullMark x f V).w n trivial).trans (Category.id_comp _)

@[reassoc]
theorem toPullMark_pullMap (n : ℕ) :
    (toPullMark x f V).app n trivial ≫ (Hypercover.pullMap f V.cover).app n trivial =
      fiberProj x f ≫ V.markedSimplex n := by
  unfold toPullMark
  erw [EtaleDiagram.fiberLift_snd]
  rfl

/-- The diagram over the marked simplex is Cartesian at every level. -/
theorem isPullback_toPullMark (n : ℕ) :
    IsPullback ((toPullMark x f V).app n trivial) (fiberProj x f)
      ((Hypercover.pullMap f V.cover).app n trivial) (V.markedSimplex n) := by
  refine IsPullback.of_right ?_ (toPullMark_pullMap x f V n)
    (Hypercover.isPullback_pullMap f V.cover n)
  rw [toPullMark_π, V.markedSimplex_π]
  exact IsPullback.of_hasPullback _ _

end RelativeHypercover

end EtaleHomotopy
