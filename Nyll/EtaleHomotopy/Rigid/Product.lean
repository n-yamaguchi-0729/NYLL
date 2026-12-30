/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.FiberProduct

/-!
# Rigid products over a prescribed base

The clopen product over a fiber product of bases yields a common
refinement over one base. Combining with change of base gives the
universal pair of rigid maps over any two prescribed base maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

namespace RigidCover

variable {P : PointFamily.{u}} {U V W X Y Z : Scheme.{u}}
  {p : U ⟶ X} {q : V ⟶ Y} {r : W ⟶ Z}

/-- The rigid fiber product over a third scheme in Friedlander's Definition 4.2. -/
theorem exists_fiberProduct (a : RigidCover P p) (b : RigidCover P q)
    {S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [IsLocallyNoetherian (pullback f g)] :
    ∃ (A : Scheme.{u}) (r : A ⟶ pullback f g) (c : RigidCover P r)
      (j : A ⟶ pullback (p ≫ f) (q ≫ g)), IsOpenImmersion j ∧ IsClosedImmersion j ∧
      c.IsProductOver a b (pullback.fst f g) (pullback.snd f g)
        (j ≫ pullback.fst _ _) (j ≫ pullback.snd _ _) :=
  a.exists_product_of_isPullback b (CategoryTheory.IsPullback.of_hasPullback f g) rfl rfl

/-- Over a fixed locally noetherian base the rigid product is a clopen
common refinement inside the ordinary fiber product. -/
theorem exists_product [IsLocallyNoetherian X] (a : RigidCover P p)
    {v : V ⟶ X} (b : RigidCover P v) :
    ∃ (A : Scheme.{u}) (r : A ⟶ X) (c : RigidCover P r) (j : A ⟶ pullback p v),
      IsOpenImmersion j ∧ IsClosedImmersion j ∧
      c.IsProductOver a b (𝟙 X) (𝟙 X) (j ≫ pullback.fst p v) (j ≫ pullback.snd p v) :=
  a.exists_product_of_isPullback b (CategoryTheory.IsPullback.id_horiz (𝟙 X))
    (Category.comp_id p).symm (Category.comp_id v).symm

/-- Existence of the universal pair of rigid maps above two maps from
a common locally noetherian base. -/
theorem exists_product_over [IsLocallyNoetherian Z]
    (a : RigidCover P p) (b : RigidCover P q) (f : Z ⟶ X) (g : Z ⟶ Y) :
    ∃ (A : Scheme.{u}) (t : A ⟶ Z) (c : RigidCover P t) (i : A ⟶ U) (j : A ⟶ V),
      c.IsProductOver a b f g i j := by
  obtain ⟨U', p', a', i, hi⟩ := a.exists_pullback f
  obtain ⟨V', q', b', j, hj⟩ := b.exists_pullback g
  obtain ⟨A, t, c, w, _, _, h⟩ := a'.exists_product b'
  refine ⟨A, t, c, (w ≫ pullback.fst p' q') ≫ i, (w ≫ pullback.snd p' q') ≫ j,
    ?_, ?_, ?_⟩
  · simpa only [Category.id_comp] using h.fst.comp hi.isHom
  · simpa only [Category.id_comp] using h.snd.comp hj.isHom
  · intro T S _ s e d k l hk hl
    obtain ⟨k', ⟨hk', hi'⟩, _⟩ := hi.existsUnique_markedLift e d k hk
    obtain ⟨l', ⟨hl', hj'⟩, _⟩ := hj.existsUnique_markedLift e d l hl
    obtain ⟨u, ⟨hu, hu₁, hu₂⟩, _⟩ := h.existsUnique_markedLift e d k' l'
      (by rw [Category.comp_id]; exact hk') (by rw [Category.comp_id]; exact hl')
    refine ⟨u, ⟨hu, ?_, ?_⟩, fun _ h' => h'.1.unique hu⟩
    · rw [← Category.assoc, hu₁, hi']
    · rw [← Category.assoc, hu₂, hj']

/-- Two rigid covers of the same base have a common rigid refinement. -/
theorem exists_common_refinement [IsLocallyNoetherian X] (a : RigidCover P p)
    {v : V ⟶ X} (b : RigidCover P v) :
    ∃ (A : Scheme.{u}) (r : A ⟶ X) (c : RigidCover P r) (i : A ⟶ U) (j : A ⟶ V),
      c.IsHom a (𝟙 X) i ∧ c.IsHom b (𝟙 X) j := by
  obtain ⟨A, t, c, w, _, _, h⟩ := a.exists_product b
  exact ⟨A, t, c, _, _, h.fst, h.snd⟩

end RigidCover

end EtaleHomotopy
