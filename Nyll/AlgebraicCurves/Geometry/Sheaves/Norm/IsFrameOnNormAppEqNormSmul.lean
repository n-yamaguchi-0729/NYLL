/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Norm.Defs
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Norm.NormFrames
public import Nyll.SchemeTheory.Modules.ExteriorPower.ExteriorPowerMapAppUnitIotaMultiEqDetSmul
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality

public import Nyll.SchemeTheory.Modules.Norm.NormFrameTransition

/-! # Norm of a section in a local frame -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open NormTransition Opposite

theorem exists_isFrameOn_normModule_and_app_eq_norm_smul
    {X X' : Scheme.{u}} (π : X' ⟶ X) (d : ℕ) [IsIso (Scheme.Modules.normModuleUnitEval π d)]
    {P : X'.Modules} (ι' : 𝟙_ X'.Modules ⟶ P) (U : X.Opens)
    (e : Fin d → Γ((Scheme.Modules.pushforward π).obj (𝟙_ X'.Modules), U))
    (he : ∀ (W : X.Opens) (hW : W ≤ U),
      ∃ b : Module.Basis (Fin d) Γ(X, W) Γ((Scheme.Modules.pushforward π).obj (𝟙_ X'.Modules), W),
        ∀ i, b i = ((Scheme.Modules.pushforward π).obj (𝟙_ X'.Modules)).presheaf.map (homOfLE
          hW).op (e i))
    (s : Γ(P, π ⁻¹ᵁ U)) (hs : Scheme.Modules.IsFrameOn s (π ⁻¹ᵁ U))
    (g : Γ(X', π ⁻¹ᵁ U)) (hg : ι'.app (π ⁻¹ᵁ U) (Scheme.Modules.toUnitSection _ 1) = g • s) :
    let : Algebra Γ(X, U) Γ(X', π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
    ∃ Ω : Γ(Scheme.Modules.normModule π d P, U), Scheme.Modules.IsFrameOn Ω U ∧
      (inv (Scheme.Modules.normModuleUnitEval π d) ≫ (Scheme.Modules.normModuleFunctor π d).map
        ι').app U
          (Scheme.Modules.toUnitSection U 1) = (Algebra.norm Γ(X, U) g) • Ω := by
  intro alg
  obtain ⟨q, _, pair, frame⟩ := IsFrameOn.exists_isFrameOn_normModule π d e he hs
  refine ⟨_, frame, ?_⟩
  let w := localWedge (M := E π) (V := U) e
  let z : Γ(normModule π d (𝟙_ X'.Modules), U) := tensorSections w q
  have eval : (normModuleUnitEval π d).app U z = toUnitSection U 1 :=
    (ihom_ev_app_tensorSections (M := det d (E π)) (N := 𝟙_ X.Modules) U w q).trans pair
  have lift : (inv (normModuleUnitEval π d)).app U (toUnitSection U 1) = z := by
    rw [← eval]
    exact congrArg (fun f : normModule π d (𝟙_ X'.Modules) ⟶ normModule π d (𝟙_ X'.Modules) =>
      f.app U z) (IsIso.hom_inv_id (normModuleUnitEval π d))
  let f := (pushforward π).map ι'
  have coeff : PresheafOfModules.ExteriorPower.appₗ f.val (op U) =
      times π (L := P) (W := U) (g • s) := by
    apply LinearMap.ext
    intro x
    change ((pushforward π).map ι').app U x = _
    rw [pushforward_map_app]
    have h := Hom.app_smul ι' (show Γ(X', π ⁻¹ᵁ U) from x) (unitSection (π ⁻¹ᵁ U))
    rw [smul_unitSection] at h
    exact h.trans (congrArg (fun t : Γ(P, π ⁻¹ᵁ U) => (show Γ(X', π ⁻¹ᵁ U) from x) • t) hg)
  obtain ⟨b, _⟩ := he U le_rfl
  have scale := volume_scale π (L := P) (W := U) b s g
    (_root_.exteriorPower.ιMulti Γ(X, U) d e)
  have image : ((sheafifiedExteriorPower X d).map f).app U w =
      Algebra.norm Γ(X, U) g • localWedge (M := (pushforward π).obj P) (V := U)
        (times π (L := P) (W := U) s ∘ e) := by
    refine (exteriorToSections_naturality d f U (_root_.exteriorPower.ιMulti Γ(X, U) d e)).trans ?_
    rw [coeff]
    exact scale.trans (congrArg
      (fun t : Γ(det d ((pushforward π).obj P), U) => Algebra.norm Γ(X, U) g • t)
      (volume_apply π (L := P) (W := U) s e))
  refine (congrArg (fun t => ((normModuleFunctor π d).map ι').app U t) lift).trans ?_
  refine (whiskerRight_app_tensorSections ((sheafifiedExteriorPower X d).map f)
    (tensorDual (det d (E π))) w q).trans ?_
  erw [image, tensorSections_smul_left]
  rfl

end AlgebraicGeometry.Scheme.Modules
