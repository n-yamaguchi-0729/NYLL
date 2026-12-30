/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.FunctionFields.Functoriality

import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality

/-! # Computing generic pullbacks from the cone of stalks -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Opposite

universe u v

namespace AlgebraicCurve.CurveModel

theorem exists_ringHom_functionField_ffEquiv_symm_stalkMap_eq_of_isIso_pullback
    {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K))
    {L : Type v} [Field L] [Algebra K L] (M : AlgebraicCurve.CurveModel K L)
    {X : Scheme.{u}} [IsIntegral X] (c : X ⟶ Spec (.of R))
    (e₀ : M.C ⟶ pullback c (Spec.map (CommRingCat.ofHom (algebraMap R K)))) [IsIso e₀]
    (he₀ : e₀ ≫ pullback.snd c _ = M.toBase) :
    ∃ Θ : X.functionField →+* L,
      (∀ (P : X) (hgenP : (e₀ ≫ pullback.fst c _).base (genericPoint M.C) ⤳ P) (z :
        X.presheaf.stalk P),
        M.ffEquiv.symm ((Scheme.Hom.stalkMap (e₀ ≫ pullback.fst c _) (genericPoint M.C)).hom
          ((X.presheaf.stalkSpecializes hgenP).hom z)) = Θ (algebraMap (X.presheaf.stalk P)
            X.functionField z)) ∧
      (∀ (x : M.C) (w : X.presheaf.stalk ((e₀ ≫ pullback.fst c _).base x)),
        M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x) M.C.functionField
          ((Scheme.Hom.stalkMap (e₀ ≫ pullback.fst c _) x).hom w)) =
          Θ (algebraMap (X.presheaf.stalk ((e₀ ≫ pullback.fst c _).base x)) X.functionField w)) ∧
      (∀ (P : X) (r : R), Θ (algebraMap (X.presheaf.stalk P) X.functionField
          ((X.presheaf.germ ⊤ P trivial).hom (c.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
            R)).inv.hom r)))) =
        algebraMap K L (algebraMap R K r)) ∧
      (IsIso (Scheme.Hom.stalkMap (e₀ ≫ pullback.fst c _) (genericPoint M.C)) → Function.Bijective
        Θ) := by
  let f := e₀ ≫ pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  have dense : DenseRange f := by
    rw [DenseRange, dense_iff_inter_open]
    intro U hu hne
    exact ⟨f (genericPoint M.C), genericPoint_mem_preimage_comp_pullback_fst_of_injective_algebraMap
      hinj c e₀ ⟨U, hu⟩ hne, genericPoint M.C, rfl⟩
  have : IsDominant f := ⟨dense⟩
  refine ⟨M.ffEquiv.symm.toRingHom.comp (f.denseFieldMap dense), ?_, ?_, ?_, ?_⟩
  · intro P h z
    change M.ffEquiv.symm _ = M.ffEquiv.symm (f.denseFieldMap dense
      (algebraMap (X.presheaf.stalk P) X.functionField z))
    apply congrArg M.ffEquiv.symm
    change f.stalkMap (genericPoint M.C) (X.presheaf.stalkSpecializes h z) =
      f.stalkMap (genericPoint M.C) (X.presheaf.stalkSpecializes
        (specializes_of_eq (f.map_genericPoint_of_denseRange dense))
        (X.presheaf.stalkSpecializes (genericPoint_specializes P) z))
    rw [TopCat.Presheaf.stalkSpecializes_comp_apply]
  · exact fun x w => congrArg M.ffEquiv.symm (f.functionFieldMap_algebraMap_stalk dense x w).symm
  · intro P r
    have : Nonempty (⊤ : X.Opens) := ⟨⟨P, trivial⟩⟩
    have base : f ≫ c = M.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
      unfold f
      rw [Category.assoc, pullback.condition, ← Category.assoc, he₀]
    have coeff : (c.affineCoefficients ≫ X.germToFunctionField ⊤) ≫
        CommRingCat.ofHom (f.denseFieldMap dense) =
          CommRingCat.ofHom (algebraMap R K) ≫
            CommRingCat.ofHom (baseToFunctionField M.toBase) := by
      apply Spec.map_injective
      refine (Spec.map_comp _ _).trans (Eq.trans ?_ (Spec.map_comp _ _).symm)
      rw [← fromSpecStalk_genericPoint_comp_base, Category.assoc, ← base,
        ← Category.assoc (M.C.fromSpecStalk _),
        ← EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk f dense,
        Category.assoc]
      exact congrArg (Spec.map (CommRingCat.ofHom (f.denseFieldMap dense)) ≫ ·)
        (Scheme.fromSpecStalk_comp_spec c (genericPoint X)).symm
    rw [X.algebraMap_germ_eq_germToFunctionField trivial, RingHom.comp_apply]
    exact (congrArg M.ffEquiv.symm (ConcreteCategory.congr_hom coeff r)).trans
      ((congrArg M.ffEquiv.symm (M.ffEquiv_algebraMap _).symm).trans (M.ffEquiv.symm_apply_apply _))
  · intro iso
    suffices H : Function.Bijective (f.denseFieldMap dense) from
      M.ffEquiv.symm.bijective.comp H
    have : IsIso (f.stalkMap (genericPoint M.C)) := iso
    exact ConcreteCategory.bijective_of_isIso
      ((X.presheaf.stalkCongr (Inseparable.of_eq
        (f.map_genericPoint_of_denseRange dense).symm)).hom ≫ f.stalkMap (genericPoint M.C))

end AlgebraicCurve.CurveModel
