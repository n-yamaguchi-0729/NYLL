/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Invertible.Invertible
import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange
public import Mathlib.RingTheory.IsTensorProduct

/-! Tensor base change for sections over affine opens. -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

/-- Section comparison over an affine open in a pullback square. -/
theorem exists_tensorProduct_linearEquiv_sections_pullback_preimage_of_isAffineOpen
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S))
    (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) (U : X.Opens) (hU : IsAffineOpen U) :
    let : Algebra S Γ(X, U) := ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appLE ⊤ U
      le_top).hom.toAlgebra
    let : Module S Γ(M, U) := Module.compHom _ (algebraMap S Γ(X, U))
    let : Algebra S' Γ(X', c ⁻¹ᵁ U) :=
      ((Scheme.ΓSpecIso (CommRingCat.of S')).inv ≫ f'.appLE ⊤ (c ⁻¹ᵁ U) le_top).hom.toAlgebra
    let : Module S' Γ((Scheme.Modules.pullback c).obj M, c ⁻¹ᵁ U) :=
      Module.compHom _ (algebraMap S' Γ(X', c ⁻¹ᵁ U))
    ∃ β : S' ⊗[S] Γ(M, U) ≃ₗ[S'] Γ((Scheme.Modules.pullback c).obj M, c ⁻¹ᵁ U),
      ∀ s : Γ(M, U), β (1 ⊗ₜ s) = (((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app
        M).app U) s := by
  have hAlg : (algebraMap S S').toAlgebra = ‹Algebra S S'› :=
    Algebra.algebra_ext _ _ fun _ => rfl
  generalize hφ : algebraMap S S' = φ at hAlg hc
  cases hAlg
  let : Algebra S S' := φ.toAlgebra
  let : M.IsQuasicoherent := M.isQuasicoherent_of_locallyTrivial hM.exists_trivialization
  let hBase := Stacks.Cech.baseRingHom_comp_app φ f f' c hc
  let : Module S Γ(M, U) := Stacks.Cech.sectionsModule f M U
  let : Module S' Γ((Scheme.Modules.pullback c).obj M, c ⁻¹ᵁ U) :=
    Stacks.Cech.sectionsModule f' ((Scheme.Modules.pullback c).obj M) (c ⁻¹ᵁ U)
  let : Module S Γ((Scheme.Modules.pullback c).obj M, c ⁻¹ᵁ U) :=
    Stacks.Cech.baseSectionsModule c M φ f' (c ⁻¹ᵁ U)
  let : IsScalarTower S S' Γ((Scheme.Modules.pullback c).obj M, c ⁻¹ᵁ U) :=
    Stacks.Cech.isScalarTowerBaseSections c M φ f' (c ⁻¹ᵁ U)
  have hbc := Stacks.Cech.isBaseChange_pullbackSectionsBaseₗ c M φ f f' hBase hU
    (Stacks.Cech.isAffineOpen_preimage_of_isPullback φ f f' c hc hU)
    (Stacks.Cech.isPushout_baseRingHom φ f f' c hc hU)
  refine ⟨hbc.equiv, fun m => ?_⟩
  change hbc.equiv ((1 : S') ⊗ₜ[S] m) = Stacks.Cech.pullbackSections c M U m
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

end AlgebraicGeometry.Scheme.Modules.IsInvertible
