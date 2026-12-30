/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.ToFunctor
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# The filtered colimit over the source

The colimit classes of stage maps form the categorical colimit in
types. Lifting the sets of maps to the joint universe of the maps and
the index objects permits large index categories.
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe w t v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

variable (X : Pro.{w, t} C)

/-- The functor sending a target to the directed diagram of hom sets to
that target, lifted to the universe in which the colimit exists. -/
def stageFamily : C ⥤ X.Iᵒᵖ ⥤ Type (max w v) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj X.diagram.op ⋙
    (Functor.whiskeringRight _ _ _).obj uliftFunctor.{w}

/-- The canonical cocone of stage maps to their classes. -/
def stageCocone (T : C) : Cocone (X.stageFamily.obj T) where
  pt := X.To T
  ι :=
    { app := fun i ↦ TypeCat.ofHom (fun f ↦ X.stage i.unop f.down)
      naturality := fun {_ _} a ↦ ConcreteCategory.hom_ext _ _
        fun f ↦ X.stage_refine a.unop f.down }

/-- The canonical cocone on the hom sets is a colimit. -/
noncomputable def stageIsColimit (T : C) : IsColimit (X.stageCocone T) := by
  apply Types.FilteredColimit.isColimitOf
  · intro x
    obtain ⟨i, f, h⟩ := X.exists_stage x
    exact ⟨op i, ULift.up f, h.symm⟩
  · intro i j f g h
    obtain ⟨k, a, b, e⟩ := (X.stage_eq_iff (i := i.unop) (i' := j.unop)
      (f := f.down) (g := g.down)).mp h
    exact ⟨op k, a.op, b.op, congrArg ULift.up e⟩

/-- The functor of points is given by taking the filtered colimits of
the lifted hom sets. -/
noncomputable def stageColimitIso : X.stageFamily ⋙ colim ≅ X.toFunctor :=
  NatIso.ofComponents
    (fun T ↦ (colimit.isColimit (X.stageFamily.obj T)).coconePointUniqueUpToIso
      (X.stageIsColimit T))
    fun {S T} f ↦ by
      change colim.map (X.stageFamily.map f) ≫ colimit.desc _ (X.stageCocone T) =
        colimit.desc _ (X.stageCocone S) ≫ X.toFunctor.map f
      apply colimit.hom_ext
      intro i
      erw [colimit.ι_map_assoc, colimit.ι_desc_assoc, colimit.ι_desc]
      rfl

end EtaleHomotopy.Pro
