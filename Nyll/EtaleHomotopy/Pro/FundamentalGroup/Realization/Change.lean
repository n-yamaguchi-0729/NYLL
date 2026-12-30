/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Supported

/-!
# Changes of frame in a single component

Agreement of transport around all based loops determines a pointed
change of frame in the component of the base object. Where both
transports are already equal, use the identity on the other components.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace EtaleHomotopy.EdgeCocycle.Supported

variable {C : Type u} [Groupoid.{v} C] {x y z : C} {G : Type w} [Group G]

private theorem map_loop (F : C ⥤ SingleObj G) (p : x ≅ y) (q : x ≅ z) (f : y ⟶ z) :
    (F.map f : G) * F.map p.hom = F.map q.hom * F.map (loop p q f).asIso.hom := by
  have e : p.hom ≫ f = (loop p q f).asIso.hom ≫ q.hom := by
    change p.hom ≫ f = (p.hom ≫ f ≫ q.inv) ≫ q.hom
    rw [Category.assoc, Category.assoc, q.inv_hom_id, Category.comp_id]
  exact (F.map_comp p.hom f).symm.trans ((congrArg F.map e).trans (F.map_comp _ _))

private theorem intertwines (F H : C ⥤ SingleObj G)
    (p : x ≅ y) (q : x ≅ z) (f : y ⟶ z)
    (h : ∀ γ : Aut x, (F.map γ.asIso.hom : G) = H.map γ.asIso.hom) :
    (H.map f : G) * (H.map p.hom * (F.map p.hom : G)⁻¹) =
      H.map q.hom * (F.map q.hom : G)⁻¹ * F.map f := by
  have e : H.map f * (H.map p.hom * (F.map p.hom : G)⁻¹) * F.map p.hom =
      H.map q.hom * (F.map q.hom : G)⁻¹ * F.map f * F.map p.hom := by
    rw [mul_assoc, inv_mul_cancel_right, map_loop H p q f, mul_assoc, map_loop F p q f,
      mul_assoc, inv_mul_cancel_left, h]
  exact mul_right_cancel e

/-- If two functors agree on loops and away from the base component, there is
a natural transformation which is the identity at the base object. -/
theorem exists_natTrans (F H : C ⥤ SingleObj G) (x : C)
    (h : ∀ γ : Aut x, (F.map γ.asIso.hom : G) = H.map γ.asIso.hom)
    (k : ∀ ⦃y z⦄ (f : y ⟶ z), ¬Nonempty (x ≅ y) → (F.map f : G) = H.map f) :
    ∃ η : F ⟶ H, (η.app x : G) = 1 := by
  classical
  let a (y : C) : G := if hy : Nonempty (x ≅ y) then
    H.map (path x y hy).hom * (F.map (path x y hy).hom : G)⁻¹ else 1
  refine ⟨⟨a, ?_⟩, ?_⟩
  · intro y z f
    change a z * F.map f = H.map f * a y
    unfold a
    by_cases hy : Nonempty (x ≅ y)
    · rw [dite_eq_left hy, dite_eq_left ((connected_iff x f).mp hy)]
      exact (intertwines F H _ _ f h).symm
    · rw [dite_eq_right hy, dite_eq_right (mt (connected_iff x f).mpr hy),
        one_mul, mul_one, k f hy]
  · change a x = 1
    unfold a
    rw [dite_eq_left (show Nonempty (x ≅ x) from ⟨Iso.refl _⟩), path_self, Iso.refl_hom,
      F.map_id, H.map_id]
    exact mul_inv_cancel (1 : G)

end EtaleHomotopy.EdgeCocycle.Supported
