/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OModulePresheafTensor
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.AffHomH0EquivHSuccEquiv
public import Nyll.SchemeTheory.Modules.Functoriality.QuasicoherentPullbackSections
import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial

/-! # Projection formula for the pullback of quasicoherent coefficients

At an affine chart, the section algebra acts by the very map used by
extension of scalars. The Stacks affine comparison therefore produces a
map of affine presheaves directly. We compare cohomology on the base and
then transport it to the inverse-image cover.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory TensorProduct
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf toOModulePresheafHom)

namespace AlgebraicGeometry.OModulePresheaf

namespace AffineProjection

variable {R : Type u} [CommRing R] {V W : Scheme.{u}} (π : V ⟶ Spec (.of R))
  (γ : W ⟶ V) [IsAffineHom γ] (N : V.Modules) [N.IsQuasicoherent]

local notation "upstairs" => toOModulePresheaf (γ ≫ π) (Functor.obj (Scheme.Modules.pullback γ) N)
local notation "direct" =>
  pushforward π γ (toOModulePresheaf (γ ≫ π) (Functor.obj (Scheme.Modules.pullback γ) N))
local notation "twisted" => OModulePresheaf.twist (pushforwardUnit π γ) N
local notation "adj" =>
  NatTrans.app (Adjunction.unit (Scheme.Modules.pullbackPushforwardAdjunction γ)) N

/-- The projection formula on an affine chart. -/
def chartEquiv (U : V.affineOpens) :
    (twisted).obj U.val ≃ₗ[Γ(V, U.val)] (direct).obj U.val :=
  let e := Scheme.Modules.affinePullbackSectionsEquiv γ U.val (γ ⁻¹ᵁ U.val)
    U.property (U.property.preimage γ) le_rfl N
  { toFun := e
    invFun := e.symm
    map_add' := map_add e
    map_smul' := fun r x => by
      let a := (γ.appLE U.val _ le_rfl).hom r
      refine Eq.trans ?_ (e.map_smul a x)
      apply congrArg e
      change (pushforwardUnit π γ).obj U.val ⊗[Γ(V, U.val)] (toOModulePresheaf π N).obj U.val at x
      rfl
    left_inv := e.symm_apply_apply
    right_inv := e.apply_symm_apply }

private theorem section_tmul (U : V.affineOpens) (r : (pushforwardUnit π γ).obj U.val)
    (x : (toOModulePresheaf π N).obj U.val) :
    chartEquiv π γ N U (show (twisted).obj U.val from r ⊗ₜ[Γ(V, U.val)] x) =
      (show Γ(W, γ ⁻¹ᵁ U.val) from r) •
        (show (upstairs).obj (γ ⁻¹ᵁ U.val) from (adj).app U.val x) := by
  have scalar := Scheme.Modules.affinePullbackSectionsEquiv_tmul γ U.val (γ ⁻¹ᵁ U.val)
    U.property (U.property.preimage γ) le_rfl N r x
  exact scalar.trans (congrArg
    (fun y : (upstairs).obj (γ ⁻¹ᵁ U.val) => (show Γ(W, γ ⁻¹ᵁ U.val) from r) • y)
    ((upstairs).res_refl_apply _ ((adj).app U.val x)))

theorem restrict {U T : V.affineOpens} (h : U.val ≤ T.val) (z : (twisted).obj T.val) :
    chartEquiv π γ N U ((twisted).res h z) = (direct).res h (chartEquiv π γ N T z) := by
  change (pushforwardUnit π γ).obj T.val ⊗[Γ(V, T.val)] (toOModulePresheaf π N).obj T.val at z
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    erw [tensor_res_tmul, section_tmul, section_tmul]
    have natural := (toOModulePresheafHom π adj).naturality_apply h x
    let i := (TopologicalSpace.Opens.map γ.base).monotone h
    exact (congrArg (fun y : (upstairs).obj (γ ⁻¹ᵁ U.val) =>
      (W.presheaf.map (homOfLE i).op).hom (show Γ(W, γ ⁻¹ᵁ T.val) from r) • y)
      natural).trans ((upstairs).res_smul i r ((adj).app T.val x)).symm
  | add x y hx hy => erw [map_add, map_add, map_add, map_add, hx, hy]

/-- Chartwise comparison for affine pushforward and tensor product. -/
def comparison : AffHom twisted direct where
  app U :=
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U.val
    (chartEquiv π γ N U).toLinearMap.restrictScalars R
  app_smul U := (chartEquiv π γ N U).map_smul
  naturality {U T} h := LinearMap.ext (restrict π γ N (U := U) (T := T) h)

theorem compare [IsSeparated π] (K : V.OrderedAffineCover) :
    Nonempty ((upstairs).H0 (K.preimage γ) ≃ₗ[R] (twisted).H0 K) ∧
      ∀ i, Nonempty ((upstairs).HSucc (K.preimage γ) i ≃ₗ[R] (twisted).HSucc K i) := by
  obtain ⟨⟨zero⟩, positive⟩ :=
    (comparison π γ N).nonempty_H0_equiv_and_HSucc_equiv_of_bijective
      (fun U => (chartEquiv π γ N U).bijective) K
  let e := pushforwardCochainEquiv γ upstairs K
  have comm := pushforwardCochainEquiv_d γ upstairs K
  refine ⟨⟨(LinearEquiv.cochainKernelEquiv ((upstairs).d (K.preimage γ))
    ((direct).d K) e comm 0).trans zero.symm⟩, fun i => ?_⟩
  obtain ⟨u⟩ := positive i
  exact ⟨(LinearEquiv.cochainQuotientEquiv ((upstairs).d (K.preimage γ))
    ((direct).d K) e comm i).trans u.symm⟩

end AffineProjection

theorem nonempty_cechEquiv_ofModules_pullback_comap_twist_pushforwardUnit
    {R : Type u} [CommRing R] {V W : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π]
    (γ : W ⟶ V) [IsAffineHom γ] (K : V.OrderedAffineCover) (N : V.Modules)
    (hN : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj N ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
        :
    Nonempty ((toOModulePresheaf (γ ≫ π) (Functor.obj (Scheme.Modules.pullback γ) N)).H0 (K.preimage
      γ) ≃ₗ[R]
        ((OModulePresheaf.pushforwardUnit π γ).twist N).H0 K) ∧
      ∀ i : ℕ, Nonempty ((toOModulePresheaf (γ ≫ π) ((Scheme.Modules.pullback γ).obj
        N)).HSucc
          (K.preimage γ) i ≃ₗ[R] ((OModulePresheaf.pushforwardUnit π γ).twist N).HSucc K i) := by
  let := N.isQuasicoherent_of_locallyTrivial hN
  exact AffineProjection.compare π γ N K

end AlgebraicGeometry.OModulePresheaf
