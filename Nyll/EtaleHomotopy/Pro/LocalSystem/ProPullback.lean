/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Slice

/-!
# Pullback on continuous cohomology with local coefficients

We treat arbitrary pro-morphisms by restricting them over the stage
of definition of the system. No strict presentation of the pro-map
is needed. The more general version over a fixed simplicial set makes
the composition law explicit.
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe w t u

namespace EtaleHomotopy.ProSSet

variable {S : SSet.{u}} {X Y Z : Pro.{w, t} SSet.{u}} {i : X.I} {j : Y.I} {k : Z.I}
  {a : X.diagram.obj i ⟶ S} {b : Y.diagram.obj j ⟶ S} {c : Z.diagram.obj k ⟶ S}

variable (n : ℕ) (L : LocalSystem S AddCommGrpCat.{u})

/-- Pull back cohomology with local coefficients over a common base.
The commuting triangle is required only up to pro-equality. -/
noncomputable def localCohomologyPullback (f : X ⟶ Y)
    (h : f.pull (Y.stage j b) = X.stage i a) :
    (localCohomology Y j n).obj (L.pullback b) ⟶
      (localCohomology X i n).obj (L.pullback a) :=
  (localCohomologyOverIso n L b).hom ≫
    Pro.Slice.pullback (sliceCoefficients.{max w t} n L) f h ≫
    (localCohomologyOverIso n L a).inv

/-- Pullback by the identity. -/
@[simp]
theorem localCohomologyPullback_id (a : X.diagram.obj i ⟶ S) :
    localCohomologyPullback n L (𝟙 X) (Pro.Hom.id_pull (X.stage i a)) = 𝟙 _ := by
  unfold localCohomologyPullback
  rw [Pro.Slice.pullback_id, Category.id_comp, Iso.hom_inv_id]

/-- Pullback by a composite is successive pullback. -/
theorem localCohomologyPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : f.pull (Y.stage j b) = X.stage i a) (h' : g.pull (Z.stage k c) = Y.stage j b) :
    localCohomologyPullback n L (f ≫ g) (Pro.Slice.comp_over f g h h') =
      localCohomologyPullback n L g h' ≫ localCohomologyPullback n L f h := by
  unfold localCohomologyPullback
  rw [Pro.Slice.pullback_comp _ f g h h']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- A pro-isomorphism induces an isomorphism on cohomology with
coefficients pulled back from the common base. -/
instance isIso_localCohomologyPullback (f : X ⟶ Y) [IsIso f]
    (h : f.pull (Y.stage j b) = X.stage i a) :
    IsIso (localCohomologyPullback n L f h) := by
  let F := sliceCoefficients.{max w t} n L
  have : IsIso (Pro.Slice.pullback F f h) :=
    inferInstanceAs (IsIso (Pro.extendMap F (Pro.Slice.restrict f h)))
  unfold localCohomologyPullback
  infer_instance

/-- A representative of the component at the stage of definition of
the coefficient system induces pullback on continuous cohomology. -/
noncomputable def localCohomologyMap (f : X ⟶ Y)
    (M : LocalSystem (Y.diagram.obj j) AddCommGrpCat.{u})
    {l : X.diagram.obj i ⟶ Y.diagram.obj j} (hl : X.stage i l = f.app j) :
    (localCohomology Y j n).obj M ⟶ (localCohomology X i n).obj (M.pullback l) :=
  localCohomologyPullback n M f (b := 𝟙 _) (a := l)
    ((X.post_id (f.app j)).trans hl.symm)

/-- Pullback along an isomorphism of pro-simplicial sets is an isomorphism. -/
instance (f : X ⟶ Y) [IsIso f] (M : LocalSystem (Y.diagram.obj j) AddCommGrpCat.{u})
    {l : X.diagram.obj i ⟶ Y.diagram.obj j} (hl : X.stage i l = f.app j) :
    IsIso (localCohomologyMap n f M hl) := by
  exact isIso_localCohomologyPullback n M f (b := 𝟙 _) (a := l)
    ((X.post_id (f.app j)).trans hl.symm)

end EtaleHomotopy.ProSSet
