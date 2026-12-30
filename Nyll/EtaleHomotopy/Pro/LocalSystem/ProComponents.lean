/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.ProPullback

/-!
# Computing pullback with local coefficients on stages

For each chosen refinement of the stage of definition, any representative
commuting with the maps to the base computes the induced map on
cohomology. Such representatives always exist by restriction.
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe w t u

namespace EtaleHomotopy.ProSSet

variable {S : SSet.{u}} {X Y Z : Pro.{w, t} SSet.{u}} {i : X.I} {j : Y.I} {k : Z.I}
  {a : X.diagram.obj i ⟶ S} {b : Y.diagram.obj j ⟶ S} {c : Z.diagram.obj k ⟶ S}

variable (n : ℕ) (L : LocalSystem S AddCommGrpCat.{u})

private theorem ι_congr {I : Type*} [Category* I] {C : Type*} [Category* C]
    [HasColimitsOfShape I C] {F G : I ⥤ C} (h : F = G) (u : I) (hu : F.obj u = G.obj u) :
    colimit.ι F u ≫ (colim.mapIso (eqToIso h)).hom = eqToHom hu ≫ colimit.ι G u := by
  subst G
  erw [CategoryTheory.Functor.mapIso_hom, colimit.ι_map]
  rfl

/-- On a selected stage the comparison with the slice construction is
the identity on the corresponding cohomology group. -/
theorem localCohomologyι_over_hom (a : X.diagram.obj i ⟶ S) (u : Over i) :
    localCohomologyι X i n (L.pullback a) u.hom ≫ (localCohomologyOverIso n L a).hom =
      Pro.extendι (sliceCoefficients.{max w t} n L) (Pro.Slice.overStage X a) u := by
  change colimit.ι ((localCohomologyDiagram X i n).obj (L.pullback a)) (op u) ≫
    (colim.mapIso (eqToIso (localCohomologyDiagram_over n L a))).hom =
    colimit.ι ((Pro.Slice.overStage X a).diagram.op ⋙ sliceCoefficients.{max w t} n L) (op u)
  have e := ι_congr (localCohomologyDiagram_over n L a) (op u) rfl
  refine e.trans ?_
  exact Category.id_comp _

/-- The inverse comparison also preserves each stage map. -/
theorem localCohomologyι_over_inv (a : X.diagram.obj i ⟶ S) (u : Over i) :
    Pro.extendι (sliceCoefficients.{max w t} n L) (Pro.Slice.overStage X a) u ≫
      (localCohomologyOverIso n L a).inv =
      localCohomologyι X i n (L.pullback a) u.hom := by
  exact (Iso.comp_inv_eq (localCohomologyOverIso n L a)).mpr
    (localCohomologyι_over_hom n L a u).symm

private theorem conjugate_comp {C : Type*} [Category* C] {P Q B D B' D' : C}
    {x : P ⟶ B} {y : Q ⟶ D} {e : B ≅ B'} {e' : D ≅ D'}
    {x' : P ⟶ B'} {y' : Q ⟶ D'} {g : B' ⟶ D'} {h : P ⟶ Q}
    (hx : x ≫ e.hom = x') (hg : x' ≫ g = h ≫ y') (hy : y' ≫ e'.inv = y) :
    x ≫ e.hom ≫ g ≫ e'.inv = h ≫ y := by
  rw [← Category.assoc, hx, ← Category.assoc, hg, Category.assoc, hy]

/-- Computation using a representative in the slice. -/
theorem localCohomologyι_pullback (f : X ⟶ Y) (h : f.pull (Y.stage j b) = X.stage i a)
    {u : Over i} {v : Over j}
    (l : (Pro.Slice.overStage X a).diagram.obj u ⟶ (Pro.Slice.overStage Y b).diagram.obj v)
    (hl : X.stage u.left l.left = f.app v.left) :
    localCohomologyι Y j n (L.pullback b) v.hom ≫ localCohomologyPullback n L f h =
      (sliceCoefficients.{max w t} n L).map l.op ≫
        localCohomologyι X i n (L.pullback a) u.hom := by
  exact conjugate_comp (localCohomologyι_over_hom n L b v)
    (Pro.Slice.ι_pullback (sliceCoefficients.{max w t} n L) f h l hl)
    (localCohomologyι_over_inv n L a u)

end EtaleHomotopy.ProSSet
