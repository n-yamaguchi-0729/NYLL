/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.MorphismProperty

/-!
# Relative presentation of a limit arrow

Pulling the components of a natural transformation back to a cone on
the target gives a diagram over the vertex. If both diagrams have
limits, the arrow of limits represents the limit of this new diagram
in the slice over the target limit.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace EtaleHomotopy

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {J : Type w} [SmallCategory J]
  {U X : J ⥤ C}

namespace LimitOver

variable (p : U ⟶ X) (c : Cone X)

/-- The objectwise base changes to a common base, with their transition maps. -/
abbrev diagram : J ⥤ Over c.pt where
  obj i := Over.mk (pullback.fst (c.π.app i) (p.app i))
  map {i j} f := Over.homMk
    (pullback.lift (pullback.fst (c.π.app i) (p.app i))
      (pullback.snd _ _ ≫ U.map f) (by
        rw [Category.assoc, p.naturality, ← Category.assoc, ← pullback.condition,
          Category.assoc, c.w])) (pullback.lift_fst _ _ _)
  map_id i := by
    apply Over.OverMorphism.ext
    simp only [Over.homMk_left, Over.id_left]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.id_comp]
    · rw [pullback.lift_snd, Category.id_comp, U.map_id, Category.comp_id]
  map_comp {i j k} f g := by
    apply Over.OverMorphism.ext
    simp only [Over.homMk_left, Over.comp_left, Functor.map_comp]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.assoc]

/-- A morphism of cones defines a cone over the relative diagram. -/
abbrev cone (d : Cone U) (r : d.pt ⟶ c.pt)
    (hr : ∀ j, r ≫ c.π.app j = d.π.app j ≫ p.app j) :
    Cone (diagram p c) where
  pt := Over.mk r
  π :=
    { app := fun i => Over.homMk (pullback.lift r (d.π.app i) (hr i))
        (pullback.lift_fst _ _ _)
      naturality := by
        intro i j f
        simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp]
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, Over.homMk_left]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc, d.w] }

/-- Forget the base of a relative cone and project its components to the source diagram. -/
abbrev forgetCone (s : Cone (diagram p c)) : Cone U where
  pt := s.pt.left
  π :=
    { app := fun i => (s.π.app i).left ≫ pullback.snd (c.π.app i) (p.app i)
      naturality := by
        intro i j f
        simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp]
        rw [← s.w f, Over.comp_left, Category.assoc]
        change (s.π.app i).left ≫ pullback.lift _ _ _ ≫ _ = _
        rw [pullback.lift_snd, Category.assoc] }

variable {c} {d : Cone U} (hd : IsLimit d) (hc : IsLimit c) (r : d.pt ⟶ c.pt)
    (hr : ∀ j, r ≫ c.π.app j = d.π.app j ≫ p.app j)

/-- The morphism induced by the limiting property of the source cone. -/
def lift (s : Cone (diagram p c)) :
    s.pt ⟶ (cone p c d r hr).pt :=
  Over.homMk (hd.lift (forgetCone p c s)) (by
    change hd.lift (forgetCone p c s) ≫ r = s.pt.hom
    apply hc.hom_ext
    intro j
    rw [Category.assoc, hr, hd.fac_assoc]
    change ((s.π.app j).left ≫ pullback.snd _ _) ≫ _ = _
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ c.π.app j) (Over.w (s.π.app j)))

/-- A morphism between limit cones determines a limit in the slice. -/
def isLimit : IsLimit (cone p c d r hr) where
  lift := lift p hd hc r hr
  fac s j := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (Over.w (lift p hd hc r hr s ≫
        (cone p c d r hr).π.app j)).trans (Over.w (s.π.app j)).symm
    · rw [Over.comp_left, Category.assoc]
      change hd.lift (forgetCone p c s) ≫ pullback.lift _ _ _ ≫ _ = _
      rw [pullback.lift_snd, hd.fac]
  uniq s m hm := by
    apply Over.OverMorphism.ext
    change m.left = hd.lift (forgetCone p c s)
    apply hd.hom_ext
    intro j
    rw [hd.fac]
    change m.left ≫ d.π.app j = (s.π.app j).left ≫ pullback.snd _ _
    rw [← hm j, Over.comp_left, Category.assoc]
    change _ = m.left ≫ pullback.lift _ _ _ ≫ _
    rw [pullback.lift_snd]

end LimitOver

end EtaleHomotopy
