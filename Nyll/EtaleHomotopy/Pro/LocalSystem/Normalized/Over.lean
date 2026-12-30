/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.SolutionMap
public import Nyll.EtaleHomotopy.Pro.Slices.ObstructionStage

/-!
# The obstruction to a normalized primitive over a simplicial set

Fix a local system and a cocycle on a base. On the slice category,
classes of primitives form the solution functor, ordinary local
cohomology in degree one less acts on solutions, and the obstruction
is the pullback of the specified cocycle class.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.LocalSystem

variable {S X Y : SSet.{u}} (L : LocalSystem S Ab.{u}) {n : ℕ}

/-- Pull a normalized cocycle back from the base. -/
abbrev pullNormalizedCocycle (z : L.normalizedCocycles n) (f : X ⟶ S) :
    (L.pullback f).normalizedCocycles n :=
  normalizedCocycleMap (L.pull f) n z

theorem pullAlong_pullNormalizedCocycle (z : L.normalizedCocycles n)
    {q : X ⟶ S} {r : Y ⟶ S} (f : X ⟶ Y) (h : f ≫ r = q) :
    normalizedCocycleMap (L.pullAlong f h) n (L.pullNormalizedCocycle z r) =
      L.pullNormalizedCocycle z q := by
  subst q
  unfold pullNormalizedCocycle
  rw [L.pull_comp]
  rfl

variable (z : L.normalizedCocycles (n + 1))

/-- Primitive classes over each object of the slice, with restriction maps. -/
def overSolutions : (Over S)ᵒᵖ ⥤ Type u where
  obj R := (L.pullback R.unop.hom).normalizedSolution (L.pullNormalizedCocycle z R.unop.hom)
  map a := ↾(normalizedSolutionMap (L.pullAlong a.unop.left (Over.w a.unop))
    (L.pullAlong_pullNormalizedCocycle z _ _))
  map_id R := ConcreteCategory.hom_ext _ _ fun x ↦
    normalizedSolutionMap_id (L.pullAlong_id R.unop.hom)
      (L.pullAlong_pullNormalizedCocycle z (𝟙 _) (Category.id_comp _)) x
  map_comp a b := ConcreteCategory.hom_ext _ _ fun x ↦
    normalizedSolutionMap_comp _ (L.pullAlong_pullNormalizedCocycle z a.unop.left (Over.w a.unop))
      _ (L.pullAlong_pullNormalizedCocycle z b.unop.left (Over.w b.unop))
      (L.pullAlong_pullNormalizedCocycle z (b.unop ≫ a.unop).left (Over.w _))
      ((L.over.map_comp a b).symm) x

/-- The actual obstruction and translation action for normalized local cochains. -/
def normalizedObstruction :
    Pro.Slice.Obstruction ((overCohomology S _ n).obj L)
      ((overCohomology S _ (n + 1)).obj L) (L.overSolutions z) where
  obstruction V := (L.pullback V.hom).normalizedClass _ (L.pullNormalizedCocycle z V.hom)
  obstruction_map l :=
    (normalizedClass_naturality (L.pullAlong l.left (Over.w l)) _).trans
      (congrArg ((L.pullback _).normalizedClass _)
        (L.pullAlong_pullNormalizedCocycle z _ (Over.w l)))
  nonempty_iff V := (L.pullback V.hom).normalizedSolution_nonempty_iff _
  translate V := (L.pullback V.hom).solutionShift _
  translate_zero V := (L.pullback V.hom).solutionShift_zero _
  translate_add V := (L.pullback V.hom).solutionShift_add _
  translate_bijective V := (L.pullback V.hom).solutionShift_bijective _
  translate_map l := solutionShift_naturality (L.pullAlong l.left (Over.w l))
    (L.pullAlong_pullNormalizedCocycle z _ _)

end EtaleHomotopy.LocalSystem
