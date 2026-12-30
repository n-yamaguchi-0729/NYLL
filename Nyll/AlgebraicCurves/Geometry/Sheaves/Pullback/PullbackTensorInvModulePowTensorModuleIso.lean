/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.InvertibleIsFrameOnApp
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealInvModuleSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoEvAppTensorUnit
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier

public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit

/-! # Restricting a difference of effective divisors away from both supports -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

private theorem offSupport {I : X.IdealSheafData} (h : I.IsInvertible)
    (avoid : ∀ y : Y, f.base y ∉ (I.support : Set X)) :
    Nonempty ((pullback f).obj I.invModule ≅ 𝟙_ Y.Modules) := by
  let U : X.Opens := I.support.compl
  have sub : Set.range f.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact avoid y
  let g := IsOpenImmersion.lift U.ι f sub
  have fac : g ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have frame := h.isInvertible_invModule.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal
    I.invModuleSection U (by
      rw [Scheme.IdealSheafData.IsInvertible.zeroSchemeIdeal_invModuleSection h]
      exact Set.disjoint_left.mpr fun _ outside inside => outside inside)
  obtain ⟨a⟩ := frame.nonempty_pullback_iso_unit U le_top le_rfl
  rw [← fac]
  exact ⟨((pullbackComp g U.ι).app _).symm ≪≫
    (pullback g).mapIso a ≪≫ pullbackTensorUnitObjIso g⟩

theorem twistOffSupport (J N : X.IdealSheafData) (hj : J.IsInvertible)
    (hn : N.IsInvertible) (r : ℕ) (aj : ∀ y : Y, f.base y ∉ (J.support : Set X))
    (an : ∀ y : Y, f.base y ∉ (N.support : Set X)) (L : X.Modules) :
    Nonempty ((pullback f).obj (L ⊗ ((J ^ r).invModule ⊗ N.module)) ≅
      (pullback f).obj L) := by
  obtain ⟨a⟩ := offSupport f (hj.pow r) (by
    cases r with
    | zero =>
      rw [pow_zero, IdealSheafData.one_eq_top, IdealSheafData.support_top]
      exact fun _ h => h
    | succ m =>
      rw [IdealSheafData.support_pow _ _ (Nat.succ_ne_zero m)]
      exact aj)
  obtain ⟨b⟩ := offSupport f hn an
  have : IsIso ((ihom.ev N.module).app (𝟙_ X.Modules)) :=
    hn.isInvertible_module.isIso_ev_app_tensorUnit
  let ev : N.module ⊗ N.invModule ≅ 𝟙_ X.Modules :=
    @asIso _ _ _ _ _ this
  let cancel := (pullbackTensorObjIso f N.module N.invModule).symm ≪≫
    (pullback f).mapIso ev ≪≫ pullbackTensorUnitObjIso f
  let unit := pullbackTensorObjIso f (J ^ r).invModule N.module ≪≫
    (a ⊗ᵢ Iso.refl _) ≪≫ (λ_ _) ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ b.symm ≪≫ cancel
  exact ⟨pullbackTensorObjIso f L _ ≪≫ whiskerLeftIso _ unit ≪≫ ρ_ _⟩

theorem nonempty_pullback_tensor_invModule_pow_tensor_module_iso_of_forall_notMem_support
    {X Y : Scheme.{u}} (i₂ : Y ⟶ X)
    (J : X.IdealSheafData) (hJ : J.IsInvertible) (N : X.IdealSheafData) (hN : N.IsInvertible) (r :
      ℕ)
    (hJsupp : ∀ y : Y, i₂.base y ∉ (J.support : Set X))
    (hNsupp : ∀ y : Y, i₂.base y ∉ (N.support : Set X))
    (L₀ : X.Modules)
    (hL₀₂ : Nonempty ((Scheme.Modules.pullback i₂).obj L₀ ≅
      (Scheme.Modules.pullback i₂).obj (SheafOfModules.unit X.ringCatSheaf))) :
    Nonempty ((Scheme.Modules.pullback i₂).obj (L₀ ⊗ ((J ^ r).invModule ⊗ N.module)) ≅
      (Scheme.Modules.pullback i₂).obj (SheafOfModules.unit X.ringCatSheaf)) := by
  obtain ⟨e⟩ := twistOffSupport i₂ J N hJ hN r hJsupp hNsupp L₀
  exact hL₀₂.map fun a => e ≪≫ a

end AlgebraicGeometry.Scheme.Modules
