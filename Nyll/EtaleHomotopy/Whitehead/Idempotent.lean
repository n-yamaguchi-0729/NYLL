/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Coskeleton

/-!
# Idempotence of the ordinary pointed coskeleton

A map to a coskeletal target extends uniquely over the unit, also for
homotopy classes. We use this for representable tests of pro-morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace EtaleHomotopy.Coskeleton

variable (n : ℕ) (X : PointedSSet.{u})

/-- The unit at the coskeleton is the coskeleton of the unit. -/
theorem pointed_map_unit :
    (pointed n).map ((pointedUnit n).app X) = (pointedUnit n).app ((pointed n).obj X) := by
  have := unit_truncation X.right (le_refl n)
  apply Under.UnderMorphism.ext
  apply hom_ext n ((unit n).app X.right)
  exact ((unit n).naturality ((unit n).app X.right)).symm

/-- The coskeleton of a coskeleton contains no new data. -/
theorem isIso_pointedUnit_pointed :
    IsIso ((pointedUnit n).app ((pointed n).obj X)) := by
  let Y := (SSet.cosk n).obj X.right
  have := unit_truncation Y (le_refl n)
  let a : Y ⟶ (SSet.cosk n).obj Y := (unit n).app Y
  let b := extend n a (𝟙 Y)
  have e : a ≫ b = 𝟙 Y := comp_extend n a _
  let j : (pointed n).obj ((pointed n).obj X) ⟶ (pointed n).obj X :=
    Under.homMk b (by
      change ((X.hom ≫ (unit n).app X.right) ≫ a) ≫ b = X.hom ≫ (unit n).app X.right
      rw [Category.assoc, e, Category.comp_id])
  refine ⟨j, Under.UnderMorphism.ext e, Under.UnderMorphism.ext ?_⟩
  change b ≫ a = 𝟙 _
  apply hom_ext n a
  rw [← Category.assoc, e, Category.id_comp, Category.comp_id]

end EtaleHomotopy.Coskeleton

namespace EtaleHomotopy.PointedSSet.HomotopyCategory

open Coskeleton

variable (n : ℕ) (A : HomotopyCategory.{u})

theorem coskeleton_toCoskeleton :
    (coskeleton n).map ((toCoskeleton n).app A) = (toCoskeleton n).app ((coskeleton n).obj A) :=
  congrArg quotient.map (pointed_map_unit n A.as)

instance : IsIso ((toCoskeleton n).app ((coskeleton n).obj A)) := by
  have := isIso_pointedUnit_pointed n A.as
  exact inferInstanceAs (IsIso (quotient.map ((pointedUnit n).app ((pointed n).obj A.as))))

end EtaleHomotopy.PointedSSet.HomotopyCategory
