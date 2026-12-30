/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Models.FunctionFields.HomAlgHom

import Nyll.AlgebraicCurves.Models.Points.IsoCompToBaseEqPlaceOfPointCongrEq
import Nyll.AlgebraicCurves.Models.Points.HomPointPlaceRestrictEq

/-! # Field automorphisms on rational points -/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicCurve.CurveModel

theorem exists_iso_fromSpecStalk_comp_eq_and_pointEquivPlace_symm_comp_eq_of_algEquiv
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {L : Type u} [Field L] [Algebra K L]
    (M : CurveModel K L) (V : L ≃ₐ[K] L) (hV : (V : L →ₐ[K] L).toRingHom.IsIntegral) :
    ∃ h : M.C ≅ M.C, h.hom ≫ M.toBase = M.toBase ∧
      M.C.fromSpecStalk (genericPoint M.C) ≫ h.hom =
        Spec.map (CommRingCat.ofHom
          (M.ffEquiv.toRingHom.comp ((V : L →ₐ[K] L).toRingHom.comp M.ffEquiv.symm.toRingHom))) ≫
          M.C.fromSpecStalk (genericPoint M.C) ∧
      ∀ P : Place K L,
        (M.pointEquivPlace.symm P).val ≫ h.hom = (M.pointEquivPlace.symm (P.restrictAlong (V : L
          →ₐ[K] L) hV)).val := by
  obtain ⟨e, base, square, image⟩ := isoOfFieldEquiv M M V hV
  refine ⟨e, base, square, fun P => ?_⟩
  let p := M.pointEquivPlace.symm P
  let q : {q : Spec (.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _} :=
    ⟨p.val ≫ e.hom, by rw [Category.assoc, base]; exact p.property⟩
  have law := pointRestriction M M V.toAlgHom hV e.hom image p q rfl
  unfold p at law
  rw [Equiv.apply_symm_apply] at law
  exact congrArg Subtype.val (M.pointEquivPlace.eq_symm_apply.mpr law.symm)

end AlgebraicCurve.CurveModel
