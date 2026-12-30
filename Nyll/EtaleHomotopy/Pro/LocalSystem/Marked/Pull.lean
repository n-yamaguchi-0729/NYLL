/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Classes

/-!
# Pullback of marked representatives

The marking is pulled back using the equality of the two base
vertices. This makes iterated pullbacks strictly compatible with
composition, including the marking.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

/-- The comparison of distinguished fibers is transitive. -/
theorem fiberPullbackIso_comp {X Y Z : SSet.{u}} (L : LocalSystem Z AddCommGrpCat.{u})
    (f : X ⟶ Y) (g : Y ⟶ Z) {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (h : f.app _ x = y) (k : g.app _ y = z) (l : (f ≫ g).app _ x = z) :
    L.fiberPullbackIso (f ≫ g) l =
      (L.pullback g).fiberPullbackIso f h ≪≫ L.fiberPullbackIso g k := by
  subst y
  subst z
  exact (Iso.refl_trans (Iso.refl _)).symm

namespace BasedClass

variable {X Y Z : PointedSSet.{u}} {M : AddCommGrpCat.{u}} {q : ℕ}

/-- Pull a representative back to the source of a pointed map. -/
def pull (a : BasedClass M q Y) (f : X ⟶ Y) : BasedClass M q X where
  system := a.system.pullback f.right
  mark := a.system.fiberPullbackIso f.right (map_baseVertex f) ≪≫ a.mark
  value := a.system.pullCohomology q f.right a.value

theorem pull_id (a : BasedClass M q X) : a.pull (𝟙 X) = a := by
  have e : a.system.fiberPullbackIso (𝟙 X.right) (map_baseVertex (𝟙 X)) =
      Iso.refl (a.system.fiber (baseVertex X)) := rfl
  unfold pull
  dsimp only [Under.id_right]
  erw [e, Iso.refl_trans, pullCohomology_id]
  rfl

theorem pull_comp (a : BasedClass M q Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    a.pull (f ≫ g) = (a.pull g).pull f := by
  have e := a.system.fiberPullbackIso_comp f.right g.right
    (map_baseVertex f) (map_baseVertex g) (map_baseVertex (f ≫ g))
  unfold pull
  dsimp only [Under.comp_right]
  erw [e, Iso.trans_assoc, pullCohomology_comp]
  rfl

theorem Related.pull {a b : BasedClass M q Y} (h : a.Related b) (f : X ⟶ Y) :
    (a.pull f).Related (b.pull f) := by
  obtain ⟨i, hi, he⟩ := h
  refine ⟨(pullbackFunctor _ f.right).mapIso i, ?_, ?_⟩
  · dsimp only [BasedClass.pull, Functor.mapIso_hom, Iso.trans_hom]
    erw [← Category.assoc, fiberPullbackIso_naturality (map_baseVertex f),
      Category.assoc, hi]
    rfl
  · dsimp only [BasedClass.pull, Functor.mapIso_hom]
    erw [← ConcreteCategory.comp_apply, ← pullCohomology_naturality,
      ConcreteCategory.comp_apply, he]

end BasedClass

end EtaleHomotopy.LocalSystem
