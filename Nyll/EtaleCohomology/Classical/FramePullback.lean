/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FrameLifts
public import Nyll.EtaleCohomology.Classical.KummerPullback
public import Nyll.EtaleCohomology.Classical.ZariskiPullback

/-!
# Pullback of regular units on open subschemes

On a transition unit, the inverse-image morphism of the étale sheaf of
units induces precisely the map on invertible functions of the two opens.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite
open EtaleCohomology.Classical

namespace EtaleCohomology

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The map of sheaves of units pulls regular units back by the structure sheaf map. -/
theorem pullback_regularOpenUnit (U : X.Opens) (a : (Γ(X, U) : Type u)ˣ) :
    onOpen (etaleMultiplicativeGroupPullback f) (f ⁻¹ᵁ U)
      (pullbackOpenSection f (etaleMultiplicativeGroupSheaf X) U (regularOpenUnit U a)) =
      regularOpenUnit (f ⁻¹ᵁ U) (Units.map (f.app U).hom.toMonoidHom a) := by
  let V := f ⁻¹ᵁ U
  let l := f.resLE U V le_rfl
  let m := etaleBaseChangeLift f (V := (opensToEtale X).obj U)
    (U := (opensToEtale Y).obj V) l (f.resLE_comp_ι le_rfl)
  have hc := etaleAbelianPullbackLocalSectionMap_coeff f
    (etaleMultiplicativeGroupSheaf X) (etaleMultiplicativeGroupSheaf Y)
    (etaleMultiplicativeGroupPullback f) (V := (opensToEtale X).obj U)
    (W := (opensToEtale Y).obj V) l (f.resLE_comp_ι le_rfl)
  rw [etaleMultiplicativeGroupPullback_adjunct] at hc
  refine (ConcreteCategory.congr_hom hc (regularOpenUnit U a)).trans ?_
  have hm : m.left ≫ pullback.fst U.ι f = l := pullback.lift_fst _ _ _
  have hr : U.topIso.inv ≫ (pullback.fst U.ι f).appTop ≫ m.left.appTop =
      f.app U ≫ V.topIso.inv := by
    change U.topIso.inv ≫ (m.left ≫ pullback.fst U.ι f).appTop = _
    rw [hm]
    have hl : l.appTop = U.topIso.hom ≫ f.appLE U V le_rfl ≫ V.topIso.inv :=
      Scheme.Hom.resLE_app_top f le_rfl
    rw [hl]
    exact (U.topIso.inv_hom_id_assoc (f.appLE U V le_rfl ≫ V.topIso.inv)).trans
      (congrArg (fun q : Γ(X, U) ⟶ Γ(Y, V) => q ≫ V.topIso.inv) (f.appLE_eq_app (U := U)))
  apply Additive.toMul.injective
  apply Units.ext
  exact ConcreteCategory.congr_hom hr a.val

end EtaleCohomology
