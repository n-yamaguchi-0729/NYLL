/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.ChangeBase
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier

/-!
# Relative effective divisors and the identity base change
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.RelEffCartierDiv

theorem forall_exists_comap_pullbackFst_eq_I_and_forall_exists_I_eq_comap_pullbackFst
    {𝒞 S T : Scheme.{u}} (f : 𝒞 ⟶ S) (g : T ⟶ S) (r : ℕ) :
    (∀ D' : RelEffCartierDiv (pullback.snd f g) r (𝟙 T),
        ∃ D : RelEffCartierDiv f r g, D.I.comap (pullback.fst (pullback.snd f g) (𝟙 T)) = D'.I) ∧
    (∀ D : RelEffCartierDiv f r g,
        ∃ D' : RelEffCartierDiv (pullback.snd f g) r (𝟙 T),
          D'.I = D.I.comap (pullback.fst (pullback.snd f g) (𝟙 T))) := by
  let p := pullback.snd f g
  let e := asIso (pullback.fst p (𝟙 T))
  have he : e.hom ≫ p = pullback.snd p (𝟙 T) :=
    pullback.condition.trans (Category.comp_id _)
  have he' : e.inv ≫ pullback.snd p (𝟙 T) = p := by
    rw [← he, Iso.inv_hom_id_assoc]
  refine ⟨fun D' => ⟨D'.transport e.symm he', ?_⟩,
    fun D => ⟨D.transport e he, rfl⟩⟩
  change (D'.I.comap e.inv).comap e.hom = D'.I
  rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]

end AlgebraicGeometry.RelEffCartierDiv
