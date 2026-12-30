/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.SheafEulerCharTwistPushforwardUnitSuccSubEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealModuleTensorInvModuleIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIsoInvModuleZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionDifferenceIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.NonzeroSectionCartier
public import Nyll.SchemeTheory.Sheaves.IdealModuleLocalGenerators

/-! # Euler differences supported on the zero divisor

Restrict the section to the integral closed subscheme. Its Cartier ideal
cancels one tensor power, and the quotient is supported on the zero locus.
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.OModulePresheaf

noncomputable section

variable {X : Scheme.{u}}

/-- Identify the kernel module with the actual ideal of functions. -/
private def coefficients (I : X.IdealSheafData) (O : X.affineOpens) :
    Γ(I.module, O.val) ≃ₗ[Γ(X, O.val)] ↥(I.ideal O) := by
  let f : Γ(I.module, O.val) →ₗ[Γ(X, O.val)] ↥(I.ideal O) :=
    { toFun := fun x => ⟨I.moduleι.app O.val x, I.moduleIota_app_mem O x⟩
      map_add' := fun x y => Subtype.ext (map_add (I.moduleι.app O.val).hom x y)
      map_smul' := fun r x => Subtype.ext (Scheme.Modules.Hom.app_smul I.moduleι r x) }
  obtain ⟨image, inj⟩ := I.range_moduleIota_app_and_injective O
  refine LinearEquiv.ofBijective f ⟨fun _ _ h => inj (congrArg Subtype.val h), ?_⟩
  intro y
  have mem : y.val ∈ Set.range (I.moduleι.app O.val) := by rw [image]; exact y.property
  obtain ⟨x, hx⟩ := mem
  exact ⟨x, Subtype.ext hx⟩

private def onSections {A B : X.Modules} (u : A ≅ B) (O : X.Opens) :
    Γ(A, O) ≃ₗ[Γ(X, O)] Γ(B, O) where
  toFun := u.hom.app O
  invFun := u.inv.app O
  map_add' := map_add _
  map_smul' := fun r x => Scheme.Modules.Hom.app_smul u.hom r x
  left_inv x := ConcreteCategory.congr_hom (congrArg (fun g : A ⟶ A => g.app O) u.hom_inv_id) x
  right_inv x := ConcreteCategory.congr_hom (congrArg (fun g : B ⟶ B => g.app O) u.inv_hom_id) x

/-- Move a tensor identity of line bundles to ideal sections on affine opens.
Its restriction law is needed on the intersections in the Čech complex. -/
private theorem ideal_pairing {I J : X.IdealSheafData} {A : X.Modules}
    (line : Scheme.Modules.IsInvertible A) (cartier : I.IsInvertible)
    (u : I.module ⊗ A ≅ J.module) :
    ∃ e : ∀ O : X.affineOpens, ↥(I.ideal O) ⊗[Γ(X, O.val)] Γ(A, O.val) ≃ₗ[Γ(X, O.val)] ↥(J.ideal O),
      ∀ (O P : X.affineOpens) (h : P.val ≤ O.val) (a : ↥(I.ideal O)) (m : Γ(A, O.val)),
        X.presheaf.map (homOfLE h).op (e O (a ⊗ₜ m) : Γ(X, O.val)) =
          e P (⟨X.presheaf.map (homOfLE h).op a, I.ideal_le_comap_ideal h a.property⟩ ⊗ₜ
            A.presheaf.map (homOfLE h).op m) := by
  let e (O : X.affineOpens) :=
    (TensorProduct.congr (coefficients I O).symm (LinearEquiv.refl Γ(X, O.val) Γ(A, O.val))).trans
      ((LinearEquiv.ofBijective (TensorProduct.lift (tensorSectionsBilin I.module A O.val))
        (cartier.isInvertible_module.bijective_lift_tensorSectionsBilin line O)).trans
        ((onSections u O.val).trans (coefficients J O)))
  have eval (O : X.affineOpens) (x : Γ(I.module, O.val)) (y : Γ(A, O.val)) :
      (e O (coefficients I O x ⊗ₜ y) : Γ(X, O.val)) =
        J.moduleι.app O.val (u.hom.app O.val (tensorSections x y)) := by
    simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply, LinearEquiv.ofBijective_apply,
      TensorProduct.lift.tmul, tensorSectionsBilin_apply]
    rfl
  refine ⟨e, ?_⟩
  intro O P h a m
  obtain ⟨x, rfl⟩ := (coefficients I O).surjective a
  have res : (⟨X.presheaf.map (homOfLE h).op (coefficients I O x),
      I.ideal_le_comap_ideal h (coefficients I O x).property⟩ : ↥(I.ideal P)) =
      coefficients I P (I.module.presheaf.map (homOfLE h).op x) :=
    Subtype.ext (ConcreteCategory.congr_hom (I.moduleι.mapPresheaf.naturality
      (homOfLE h).op) x).symm
  rw [res, eval, eval, ← map_tensorSections]
  exact (ConcreteCategory.congr_hom
    ((u.hom ≫ J.moduleι).mapPresheaf.naturality (homOfLE h).op) (tensorSections x m)).symm

end

open CartierDifference

theorem exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_of_not_subset_support_zeroSchemeIdeal
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (s : 𝟙_ V.Modules ⟶ L)
    (Z₀ : Closeds V) (_hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (hs : ¬ (Z₀ : Set V) ⊆ (Scheme.Modules.zeroSchemeIdeal s).support) :
    ∃ (Y₁ : Closeds V) (G₁ : OModulePresheaf π),
      Y₁ < Z₀ ∧ (Y₁ : Set V) ⊆ (Scheme.Modules.zeroSchemeIdeal s).support ∧
      G₁.IsCoherent ∧ G₁.IsQuasicoherent ∧ G₁.SupportedIn Y₁ ∧
      ∀ n : ℕ,
        ((OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal
          Z₀).subschemeι).twist
              (L.tensorPow (n + 1))).eulerChar K -
          ((OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal
            Z₀).subschemeι).twist
              (L.tensorPow n)).eulerChar K =
        (G₁.twist (L.tensorPow (n + 1))).eulerChar K := by
  have : IsIntegral (ZZ Z₀) := hint
  have line : Scheme.Modules.IsInvertible L := ⟨hL⟩
  have pulled : Scheme.Modules.IsInvertible (M Z₀ L) := line.pullback (ι Z₀)
  let t := pullbackUnitHom (ι Z₀) s
  let I := zeroSchemeIdeal t
  have locus : (I.support : Set (ZZ Z₀)) = (ι Z₀).base ⁻¹' (zeroSchemeIdeal s).support :=
    line.support_zeroSchemeIdeal_pullback (ι Z₀) s
  have subset : (YI Z₀ I : Set V) ⊆ (zeroSchemeIdeal s).support := by
    rintro _ ⟨x, rfl⟩
    change I.subschemeι.base x ∈ (ι Z₀).base ⁻¹' (zeroSchemeIdeal s).support
    rw [← locus, ← I.range_subschemeι]
    exact ⟨x, rfl⟩
  have smaller : YI Z₀ I < Z₀ :=
    lt_of_le_not_ge (YI_le Z₀ I) (fun le => hs (Set.Subset.trans le subset))
  have regular : t ≠ 0 := by
    intro zero
    apply hs
    rw [← range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ (ι Z₀).base ⁻¹' (zeroSchemeIdeal s).support
    rw [← locus]
    unfold I
    rw [zero, zeroSchemeIdeal_zero, Scheme.IdealSheafData.support_bot]
    trivial
  have cartier : I.IsInvertible := pulled.isInvertible_zeroSchemeIdeal_of_ne_zero t regular
  obtain ⟨iso, -⟩ := pulled.exists_iso_invModule_zeroSchemeIdeal t cartier
  obtain ⟨cancel⟩ := cartier.nonempty_module_tensor_invModule_iso.1
  obtain ⟨e, natural⟩ := ideal_pairing pulled cartier
    (whiskerLeftIso I.module iso ≪≫ cancel ≪≫ Scheme.IdealSheafData.topModuleIso.symm)
  obtain ⟨coh, qc, supp⟩ :=
    isCoherent_isQuasicoherent_supportedIn_pushforwardUnit π (I.subschemeι ≫ ι Z₀)
  refine ⟨YI Z₀ I, OZI π Z₀ I, smaller, subset, coh, qc, supp, ?_⟩
  intro n
  rw [euler_difference π K L hL Z₀ I ⊤ e natural n]
  have empty : YI Z₀ ⊤ = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨w, rfl⟩
    exact isEmptyElim w
  have vanishes : ((OZI π Z₀ ⊤).twist (L.tensorPow n)).SupportedIn ⊥ := by
    have h : (OZI π Z₀ ⊤).SupportedIn (YI Z₀ ⊤) :=
      (isCoherent_isQuasicoherent_supportedIn_pushforwardUnit π
        ((⊤ : (ZZ Z₀).IdealSheafData).subschemeι ≫ ι Z₀)).2.2
    rw [empty] at h
    exact ((OZI π Z₀ ⊤).isQuasicoherent_isCoherent_supportedIn_tensor
      (toOModulePresheaf π (L.tensorPow n))).2.2 ⊥ (Or.inl h)
  have zero : ((OZI π Z₀ ⊤).twist (L.tensorPow n)).eulerChar K = 0 :=
    eulerChar_eq_zero_of_subsingleton _ K (fun U => vanishes U (by rw [Closeds.coe_bot,
      Set.inter_empty]))
  rw [zero, sub_zero]

end AlgebraicGeometry.OModulePresheaf
