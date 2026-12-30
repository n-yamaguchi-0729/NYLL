/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Functor
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Change

/-!
# Invariance of the set of marked classes

Pullback must induce an equivalence of local systems and isomorphisms on
their cohomology. The marking is recovered by evaluating an isomorphism
over the chosen vertex. This step does not assume connectedness.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.LocalSystem

variable {X Y : PointedSSet.{u}} {M : AddCommGrpCat.{u}} {q : ℕ} (f : X ⟶ Y)
  [(pullbackFunctor AddCommGrpCat.{u} f.right).IsEquivalence]
  (h : ∀ L : LocalSystem Y.right AddCommGrpCat.{u}, IsIso (L.pullCohomology q f.right))

include h

/-- A marked change of coefficients and class descends uniquely on systems. -/
theorem BasedClass.related_of_pull {a b : BasedClass M q Y}
    (k : (a.pull f).Related (b.pull f)) : a.Related b := by
  let F := pullbackFunctor AddCommGrpCat.{u} f.right
  obtain ⟨i, hi, hv⟩ := k
  let e := F.preimageIso (X := a.system) (Y := b.system) i
  have eq : (pullbackFunctor _ f.right).map e.hom = i.hom := F.map_preimage i.hom
  refine ⟨e, ?_, ?_⟩
  · apply (cancel_epi (a.system.fiberPullbackIso f.right (map_baseVertex f)).hom).mp
    erw [← Category.assoc, ← fiberPullbackIso_naturality, eq, Category.assoc]
    exact hi
  · apply ((ConcreteCategory.isIso_iff_bijective _).mp (h b.system)).injective
    erw [← ConcreteCategory.comp_apply, pullCohomology_naturality, eq,
      ConcreteCategory.comp_apply]
    exact hv

/-- A representative on the source comes from a representative on the target. -/
theorem BasedClass.exists_pull (a : BasedClass M q X) :
    ∃ b : BasedClass M q Y, (b.pull f).Related a := by
  let F := pullbackFunctor AddCommGrpCat.{u} f.right
  let L := F.objPreimage a.system
  let i : L.pullback f.right ≅ a.system := F.objObjPreimageIso _
  let t := L.fiberPullbackIso f.right (map_baseVertex f)
  let e := ((isLocalSystem _ _).ι.mapIso i).app (op (X.right.elementsMk _ (baseVertex X)))
  let m : L.fiber (baseVertex Y) ≅ M := t.symm ≪≫ e ≪≫ a.mark
  have := h L
  let g := L.pullCohomology q f.right ≫ (cohomologyFunctor X.right q).map i.hom
  obtain ⟨v, hv⟩ := ((ConcreteCategory.isIso_iff_bijective g).mp
    (by unfold g; infer_instance)).surjective a.value
  refine ⟨⟨L, m, v⟩, i, ?_, hv⟩
  change e.hom ≫ a.mark.hom = (t ≪≫ t.symm ≪≫ e ≪≫ a.mark).hom
  rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  rfl

/-- A criterion for invariance of all marked classes of one degree. -/
theorem bijective_markedCohomology_pull (M : AddCommGrpCat.{u}) :
    Function.Bijective (MarkedCohomology.pull (M := M) (q := q) f) := by
  constructor
  · intro x y e
    obtain ⟨a, rfl⟩ := x.exists_rep
    obtain ⟨b, rfl⟩ := y.exists_rep
    exact BasedClass.toClass_eq_iff.mpr
      (BasedClass.related_of_pull f h (BasedClass.toClass_eq_iff.mp e))
  · intro x
    obtain ⟨a, rfl⟩ := x.exists_rep
    obtain ⟨b, hb⟩ := a.exists_pull f h
    exact ⟨b.toClass, BasedClass.toClass_eq_iff.mpr hb⟩

end EtaleHomotopy.LocalSystem
