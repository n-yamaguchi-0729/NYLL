/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.RelEffCartierDivTwist2
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.JacobianVarieties.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.InvertibleSectionIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulInvModuleIsoTensor
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInIEqMul
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleRigidifyPullbackTensorIso
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackLineBundlePullbackIso
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.SchemeTheory.LocalGeometry.LocalRepresentabilityULift
public import Nyll.AlgebraicCurves.Geometry.Schemes.Limits.AffineLimit
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDivRestrict

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf

/-! # Supported charts by restriction and cancellation -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

namespace SupportedChart

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 _) c} {t : T ⟶ Spec (.of R)}

/-- Cancel the two middle factors first, then the outer dual pair. -/
private noncomputable def contract {X : Scheme.{u}} (A B D N : X.Modules)
    (i : (A ⊗ B) ≅ 𝟙_ X.Modules) (j : (D ⊗ N) ≅ 𝟙_ X.Modules) :
    ((A ⊗ D) ⊗ (N ⊗ B)) ≅ 𝟙_ X.Modules :=
  (α_ _ _ _) ≪≫ (Iso.refl _ ⊗ᵢ
    ((α_ _ _ _).symm ≪≫ (j ⊗ᵢ Iso.refl _) ≪≫ (λ_ _))) ≪≫ i

/-- A section presenting the positive part determines the normalized bundle. -/
theorem normalize {g e : ℕ} (L : RigidifiedLineBundle c ε t)
    {I : (pullback c t).IdealSheafData} (hi : I.IsInvertible)
    {A : RelEffCartierDiv c g t} {B : RelEffCartierDiv c e t}
    (ha : A.I.IsInvertible) (hb : B.I.IsInvertible)
    (D : RelEffCartierDiv c (g + e) t) (eq : D.I = A.I * B.I)
    {N : T.Modules} (hn : Scheme.Modules.IsInvertible N)
    (line : A.lineBundle ≅ (L.L ⊗ (I.invModule ⊗ B.idealModule)) ⊗
      (Scheme.Modules.pullback (pullback.snd c t)).obj N) :
    Nonempty (Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
      (D.lineBundle ⊗ I.module) ≅ L.L) := by
  let P := (Scheme.Modules.pullback (pullback.snd c t)).obj N
  let reduce : ((I.invModule ⊗ B.idealModule) ⊗ (B.lineBundle ⊗ I.module)) ≅ 𝟙_ _ :=
    contract _ _ _ _ ((β_ _ _) ≪≫ hi.isInvertible_module.dual.2.some)
      hb.isInvertible_module.dual.2.some
  let split : D.lineBundle ≅ P ⊗ ((L.L ⊗ (I.invModule ⊗ B.idealModule)) ⊗ B.lineBundle) :=
    eqToIso (congrArg Scheme.IdealSheafData.invModule eq) ≪≫
      (ha.nonempty_mul_invModule_iso_tensor hb).some ≪≫
      ((line ≪≫ (β_ _ _)) ⊗ᵢ Iso.refl _) ≪≫ (α_ _ _ _)
  let e : D.lineBundle ⊗ I.module ≅ P ⊗ L.L :=
    (split ⊗ᵢ Iso.refl _) ≪≫ (α_ _ _ _) ≪≫
      (Iso.refl P ⊗ᵢ ((α_ _ _ _) ≪≫ (α_ _ _ _) ≪≫ (Iso.refl _ ⊗ᵢ reduce) ≪≫ (ρ_ _)))
  exact ⟨Scheme.Modules.rigidifyMapIso _ _ e ≪≫
    (Scheme.Modules.IsInvertible.nonempty_rigidify_pullback_tensor_iso
      (rigSection_snd ε t) hn L.isInvertible).some ≪≫
    (RigidifiedLineBundle.nonempty_ofInvertible_iso_of_rigidified L).some⟩

/-- Restrict a tensor with a moving negative divisor to a test scheme. -/
theorem restrict {V : Scheme.{u}} {v : V ⟶ Spec (.of R)} (ψ : SchemeHomOver v t)
    (L : RigidifiedLineBundle c ε t) {e : ℕ} (B : RelEffCartierDiv c e (𝟙 _))
    (ht : (B.pullbackAlong t (Category.comp_id _)).I.IsInvertible)
    (hv : (B.pullbackAlong v (Category.comp_id _)).I.IsInvertible)
    {M : (pullback c t).Modules} {N : (pullback c v).Modules}
    (i : (Scheme.Modules.pullback (baseChangeSnd c ψ)).obj M ≅ N) :
    Nonempty (((L.pullbackAlong ψ).L ⊗
      (N ⊗ (B.pullbackAlong v (Category.comp_id _)).idealModule)) ≅
      (Scheme.Modules.pullback (baseChangeSnd c ψ)).obj
        (L.L ⊗ (M ⊗ (B.pullbackAlong t (Category.comp_id _)).idealModule))) := by
  let j := baseChangeSnd c ψ
  let J := (B.pullbackAlong t (Category.comp_id _)).I
  have eq : J.comap j = (B.pullbackAlong v (Category.comp_id _)).I :=
    by
      dsimp only [J, j]
      rcases ψ with ⟨φ, rfl⟩
      exact congrArg RelEffCartierDiv.I (B.pullbackAlong_comp t (Category.comp_id _) φ rfl)
  have := Scheme.IdealSheafData.IsInvertible.isIso_pullbackModuleComparison j ht
    (show (J.comap j).IsInvertible by rw [eq]; exact hv)
  let b := asIso (Stacks.Divisors.pullbackIdealSheafComapMap j J) ≪≫ eqToIso
    (congrArg Scheme.IdealSheafData.module eq)
  exact ⟨(Scheme.Modules.pullbackTensorObjIso j L.L (M ⊗ J.module) ≪≫
    (Iso.refl _ ⊗ᵢ (Scheme.Modules.pullbackTensorObjIso j M J.module ≪≫ (i ⊗ᵢ b)))).symm⟩

theorem vanishing (W : T.Opens) {M : (pullback c t).Modules}
    {N : (pullback c (W.ι ≫ t)).Modules}
    (i : N ≅ (Scheme.Modules.pullback
      (baseChangeSnd c (⟨W.ι, rfl⟩ : SchemeHomOver (W.ι ≫ t) t))).obj M)
    (h : ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ T), Set.range ⇑s ⊆ (W : Set T) →
      ∀ (V : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
        Subsingleton (V.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1)
    (k : Type u) [Field k] (s : Spec (.of k) ⟶ (W : Scheme.{u}))
    (V : (pullback (pullback.snd c (W.ι ≫ t)) s).TwoAffineOpenCover) :
    Subsingleton (V.sectionsOf (fibreAt c (W.ι ≫ t) s) (fibreModule c (W.ι ≫ t) s N)).H1 := by
  let ψ : SchemeHomOver (W.ι ≫ t) t := ⟨W.ι, rfl⟩
  let a := pullback.fst (pullback.snd c (W.ι ≫ t)) s
  have sq := (IsPullback.of_hasPullback (pullback.snd c (W.ι ≫ t)) s).paste_horiz
    (isPullback_baseChangeSnd c ψ)
  obtain ⟨V', _, ⟨equiv⟩⟩ := exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback
    c t M (s ≫ W.ι) (fibreAt c (W.ι ≫ t) s) (a ≫ baseChangeSnd c ψ) sq
    (fibreModule c (W.ι ≫ t) s N)
    ((Scheme.Modules.pullback a).mapIso i ≪≫
      (Scheme.Modules.pullbackComp a (baseChangeSnd c ψ)).app M) V
  have := h k (s ≫ W.ι) (by rintro _ ⟨y, rfl⟩; exact (s y).property) V'
  exact equiv.toEquiv.subsingleton

end SupportedChart

theorem
exists_relEffCartierDiv_supportedIn_rigidify_iso_of_subsingleton_H1_of_support_subset
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (g e ρ : ℕ) (hr : g + e = ρ)
    (E : RelEffCartierDiv c ρ (𝟙 (Spec (CommRingCat.of R)))) (hEU : E.SupportedIn U)
    (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R)))) (hDγ : Dγ.SupportedIn U)
    (hsect : ∀ ⦃V : Scheme.{u}⦄ (u : V ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType u] (M :
      (pullback c u).Modules),
      Scheme.Modules.IsInvertible M →
      (∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ V) (𝒲 : (pullback (pullback.snd c u)
        s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c u s) (fibreModule c u s M)).H1 ∧
          Module.finrank k (𝒲.sectionsOf (fibreAt c u s) (fibreModule c u s M)).H0 = 1) →
      (∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ V)
        (σ : 𝟙_ (pullback c (x ≫ u)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x
          rfl)).obj M), σ ≠ 0 →
        ∃ Dx : RelEffCartierDiv c g (x ≫ u), Dx.I = Scheme.Modules.zeroSchemeIdeal σ ∧
          Dx.SupportedIn U) →
      ∃ (D₀ : RelEffCartierDiv c g u) (N : V.Modules), Scheme.Modules.IsInvertible N ∧
        Nonempty (D₀.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c u)).obj N) ∧
        ∀ (d' : ℕ) (D' : RelEffCartierDiv c d' u) (N' : V.Modules), Scheme.Modules.IsInvertible N'
          → D'.SupportedIn U →
          Nonempty (D'.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c u)).obj N') → D'.I
            = D₀.I)
    (hZfibγ : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t), FibrewiseAlgEquivZero L →
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ T)
        (σ : 𝟙_ (pullback c (x ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj
          (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
            (Category.comp_id t)).idealModule))), σ ≠ 0 →
        ((Scheme.Modules.zeroSchemeIdeal σ).support : Set ↥(pullback c (x ≫ t))) ⊆ ((pullback.fst c
          (x ≫ t)) ⁻¹ᵁ U : Set ↥(pullback c (x ≫ t))) →
        ∃ Dx : RelEffCartierDiv c g (x ≫ t), Dx.I = Scheme.Modules.zeroSchemeIdeal σ ∧
          Dx.SupportedIn U)
    (hH0one : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) (L : RigidifiedLineBundle c ε
      t), FibrewiseAlgEquivZero L →
      ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T) (𝒲 : (pullback (pullback.snd c t)
        s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
          (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
            (Category.comp_id t)).idealModule)))).H1 →
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
          (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
            (Category.comp_id t)).idealModule)))).H0 = 1)
    (havoid : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t), FibrewiseAlgEquivZero L →
      (∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ T)
        (σ : 𝟙_ (pullback c (x ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj
          (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
            (Category.comp_id t)).idealModule))),
        σ ≠ 0 → ((Scheme.Modules.zeroSchemeIdeal σ).support : Set ↥(pullback c (x ≫ t))) ⊆
          ((pullback.fst c (x ≫ t)) ⁻¹ᵁ U : Set ↥(pullback c (x ≫ t)))) →
      ∀ (D₀ : RelEffCartierDiv c g t) (N : T.Modules), Scheme.Modules.IsInvertible N →
        Nonempty (D₀.lineBundle ≅
          (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
            (Category.comp_id t)).idealModule)) ⊗
            (Scheme.Modules.pullback (pullback.snd c t)).obj N) →
        D₀.SupportedIn U)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L) (W : T.Opens)
    (hW : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T), Set.range ⇑s ⊆ (W : Set T) →
      ∀ (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
          (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
            (Category.comp_id t)).idealModule)))).H1)
    (hWfin : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ (W :
      Scheme.{u}))
      (σ : 𝟙_ (pullback c (x ≫ W.ι ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x
        rfl)).obj
        ((L.pullbackAlong (⟨W.ι, rfl⟩ : SchemeHomOver (W.ι ≫ t) t)).L ⊗
          ((E.pullbackAlong (W.ι ≫ t) (Category.comp_id _)).lineBundle ⊗ (Dγ.pullbackAlong (W.ι ≫
            t) (Category.comp_id _)).idealModule))),
      σ ≠ 0 → ((Scheme.Modules.zeroSchemeIdeal σ).support : Set ↥(pullback c (x ≫ W.ι ≫ t))) ⊆
        ((pullback.fst c (x ≫ W.ι ≫ t)) ⁻¹ᵁ U : Set ↥(pullback c (x ≫ W.ι ≫ t)))) :
    ∃ (D : RelEffCartierDiv c ρ (W.ι ≫ t)) (D₀ : RelEffCartierDiv c g (W.ι ≫ t)),
      D.I = D₀.I * (Dγ.pullbackAlong (W.ι ≫ t) (Category.comp_id _)).I ∧
      Nonempty (Scheme.Modules.rigidify (RelPicard.rigSection c (W.ι ≫ t) ε) (pullback.snd c (W.ι ≫
        t))
          (D.lineBundle ⊗ (E.pullbackAlong (W.ι ≫ t) (Category.comp_id _)).idealModule) ≅
        (L.pullbackAlong (⟨W.ι, rfl⟩ : SchemeHomOver (W.ι ≫ t) t)).L) ∧
      D₀.SupportedIn U := by
  subst ρ
  let u := W.ι ≫ t
  let ψ : SchemeHomOver u t := ⟨W.ι, rfl⟩
  let M := L.pullbackAlong ψ
  have zero : FibrewiseAlgEquivZero M := hL.pullback ψ
  let B := Dγ.pullbackAlong u (Category.comp_id _)
  have inside : B.SupportedIn U := hDγ.pullbackAlong _ _
  have neg := B.isInvertible_I_of_supportedIn U inside
  have pos := (E.pullbackAlong u (Category.comp_id _)).isInvertible_I_of_supportedIn U
    (hEU.pullbackAlong _ _)
  obtain ⟨base⟩ :=
    RelEffCartierDiv.nonempty_pullback_lineBundle_pullbackAlong_iso_of_supportedIn R c U E hEU ψ
  obtain ⟨transport⟩ := SupportedChart.restrict ψ L Dγ
    ((Dγ.pullbackAlong t (Category.comp_id _)).isInvertible_I_of_supportedIn U
      (hDγ.pullbackAlong _ _)) neg base
  have inv := M.isInvertible.tensor (pos.isInvertible_invModule.tensor neg.isInvertible_module)
  obtain ⟨A, N, hn, ⟨line⟩, _⟩ := hsect u _ inv (fun k _ s V => by
    have vanish := SupportedChart.vanishing (c := c) (t := t) W transport hW k s V
    exact ⟨vanish, hH0one u M zero k s V vanish⟩)
    (fun k _ _ x σ nz => hZfibγ u M zero k x σ nz (hWfin k x σ nz))
  have support := havoid u M zero hWfin A N hn ⟨line⟩
  obtain ⟨D, prod, _⟩ := RelEffCartierDiv.exists_supportedIn_I_eq_mul_of_supportedIn U A B
    support inside
  exact ⟨D, A, prod, SupportedChart.normalize (A := A) (B := B) M pos
    (A.isInvertible_I_of_supportedIn U support)
    neg D prod hn line, support⟩

end AlgebraicGeometry.RelPicard
