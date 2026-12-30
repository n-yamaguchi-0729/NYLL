/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoPullbackOpenCover
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.BijectiveAlgebraMapAppTop
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackBaseChangeSndIsoUnit

/-! # Triviality on the cover of all trivializing opens -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

theorem nonempty_iso_unit_of_forall_pullbackAlong_point
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
    [IsProper c] [IsIntegral X] (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t] [IsReduced T]
    (M : RigidifiedLineBundle c ε t)
    (hM : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) t,
      Nonempty ((M.pullbackAlong τ).L ≅
        SheafOfModules.unit (Limits.pullback c (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf)) :
    Nonempty (M.L ≅ SheafOfModules.unit (Limits.pullback c t).ringCatSheaf) := by
  let restriction (U : T.Opens) : SchemeHomOver (U.ι ≫ t) t := ⟨U.ι, rfl⟩
  let charts := {U : T.Opens //
    Nonempty ((M.pullbackAlong (restriction U)).L ≅
      SheafOfModules.unit (pullback c (U.ι ≫ t)).ringCatSheaf)}
  have cover (x : T) : ∃ i : charts, x ∈ Set.range i.val.ι.base := by
    obtain ⟨U, mem, trivialization⟩ :=
      Scheme.Modules.IsInvertible.exists_nonempty_pullback_baseChangeSnd_iso_unit_of_forall_point
        k c t M.L M.isInvertible hM x
    refine ⟨⟨U, trivialization⟩, ?_⟩
    change x ∈ Set.range U.ι.base
    rw [Scheme.Opens.range_ι]
    exact mem
  refine nonempty_iso_of_pullbackAlong_openCover_of_bijective_sections k c ε ?_ t
    (U := fun i : charts => (i.val : Scheme.{u})) (fun i => i.val.ι ≫ t)
    (fun i => restriction i.val) cover M (unit t) ?_
  · intro A _ _
    exact Scheme.bijective_algebraMap_sections_baseChange_of_bijective_of_field k c
      (Scheme.bijective_algebraMap_sections_of_isProper_of_isIntegral k c) A
  · intro i
    exact i.property.map fun e =>
      e ≪≫ (Scheme.Modules.pullbackUnitIso (baseChangeSnd c (restriction i.val))).symm

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
