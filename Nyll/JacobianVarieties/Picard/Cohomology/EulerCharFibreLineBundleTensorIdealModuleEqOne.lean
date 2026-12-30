/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InverseIdealPowerEulerCharacteristic
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIsoPointDifferenceModule
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.EulerCharFibreSectionTwistTensorIdealModuleEqOne
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInOfPoint

/-! # Euler numbers of signed divisors on the smooth part of a fibre -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

section Degree

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    [IsProper c] {k : Type u} [Field k] (x : Spec (.of k) ⟶ Spec (.of R))

private theorem supportedDegree (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {n : ℕ} (D : RelEffCartierDiv c n (𝟙 _)) (inside : D.SupportedIn U)
    (V : (pullback c x).TwoAffineOpenCover) :
    Scheme.IdealSheafData.HasEulerDegree (mapOnProdOver c x (Category.comp_id x))
      (pullback.snd c x) V D.I n := by
  let E := D.pullbackAlong x (Category.comp_id x)
  have line := E.isInvertible_I_of_supportedIn U (inside.pullbackAlong _ _)
  exact Scheme.IdealSheafData.IsInvertible.hasEulerDegree
    (mapOnProdOver c x (Category.comp_id x)) (pullback.snd c x) V
    (D.isInvertible_I_of_supportedIn U inside) line E.isFinite E.finrank_eq

omit [IsProper c] in
private theorem differenceOnFibre {I J : (pullback c (𝟙 (Spec (.of R)))).IdealSheafData}
    {a b : ℤ}
    (pos : ∀ V : (pullback c x).TwoAffineOpenCover,
      Scheme.IdealSheafData.HasEulerDegree (mapOnProdOver c x (Category.comp_id x))
        (pullback.snd c x) V I a)
    (neg : ∀ V : (pullback c x).TwoAffineOpenCover,
      Scheme.IdealSheafData.HasEulerDegree (mapOnProdOver c x (Category.comp_id x))
        (pullback.snd c x) V J b)
    (W : (pullback (pullback.snd c (𝟙 _)) x).TwoAffineOpenCover) :
    W.eulerNumber (fibreAt c (𝟙 _) x) (fibreModule c (𝟙 _) x (I.invModule ⊗ J.module)) =
      W.eulerNumber (fibreAt c (𝟙 _) x) (𝟙_ _) - b + a := by
  let φ := fibreIso c (𝟙 _) x x (Category.comp_id x)
  let j := mapOnProdOver c x (Category.comp_id x)
  let y := pullback.snd c x
  let z := fibreAt c (𝟙 _) x
  have baseEq := fibreIso_inv_fibreAt c (𝟙 _) x x (Category.comp_id x)
  obtain ⟨V, l, r, ⟨h₀⟩, ⟨h₁⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    y z φ.symm baseEq W (𝟙_ _) (𝟙_ _) (Scheme.Modules.pullbackUnitIso φ.inv).symm
  have unit : V.eulerNumber y (𝟙_ _) = W.eulerNumber z (𝟙_ _) := by
    unfold Scheme.TwoAffineOpenCover.eulerNumber
    rw [h₀.finrank_eq, h₁.finrank_eq]
  have transport (M : (pullback c (𝟙 (Spec (.of R)))).Modules) :
      V.eulerNumber y ((Scheme.Modules.pullback j).obj M) =
        W.eulerNumber z (fibreModule c (𝟙 _) x M) :=
    eulerNumber_transport φ.symm baseEq V W l r
      (Scheme.Modules.isoPullbackInvOfIso φ
        (fibreModuleIso c (𝟙 _) x x (Category.comp_id x) M))
  have shift : V.eulerNumber y ((Scheme.Modules.pullback j).obj J.module) =
      W.eulerNumber z (𝟙_ _) - b := by
    refine (V.eulerNumber_iso y ((Scheme.Modules.pullback j).mapIso (ρ_ J.module).symm)).trans ?_
    refine ((neg V).untwist (Scheme.Modules.IsInvertible.unit _)).trans ?_
    exact congrArg (· - b) ((V.eulerNumber_iso y (Scheme.Modules.pullbackUnitIso j)).trans unit)
  exact (transport _).symm.trans (((pos V).twist (neg V).invertible.isInvertible_module).trans
    (congrArg (· + a) shift))

end Degree

theorem eulerChar_fibre_lineBundle_tensor_idealModule_eq_one_of_supportedIn
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (g e ρ : ℕ) (hr : g + e = ρ)
    (E : RelEffCartierDiv c ρ (𝟙 (Spec (CommRingCat.of R)))) (hEU : E.SupportedIn U)
    (D : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R)))) (hDU : D.SupportedIn U)
    (k : Type u) [Field k] (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (hH0 : ∀ 𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover,
      Module.finrank k ↥(𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (SheafOfModules.unit (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R))))
          x).ringCatSheaf)).H0 = 1)
    (hg : ∀ 𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover,
      Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (SheafOfModules.unit (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R))))
          x).ringCatSheaf)).H1 = g)
    (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover) :
    (Module.finrank k ↥(𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (fibreModule c (𝟙 _) x (E.lineBundle ⊗ D.idealModule))).H0 : ℤ) -
      Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (fibreModule c (𝟙 _) x (E.lineBundle ⊗ D.idealModule))).H1 = 1 := by
  refine (differenceOnFibre x (supportedDegree x U E hEU)
    (supportedDegree x U D hDU) 𝒲).trans ?_
  unfold Scheme.TwoAffineOpenCover.eulerNumber
  erw [hH0 𝒲, hg 𝒲]
  omega

theorem eulerChar_fibre_sectionTwist_tensor_idealModule_eq_one_of_supportedIn
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (hεU : Set.range ε.val ⊆ (U : Set C))
    (g e r : ℕ) (hr : g + e = r)
    (D : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R)))) (hDU : D.SupportedIn U)
    (k : Type u) [Field k] (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (hH0 : ∀ 𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover,
      Module.finrank k ↥(𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (SheafOfModules.unit (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R))))
          x).ringCatSheaf)).H0 = 1)
    (hg : ∀ 𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover,
      Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (SheafOfModules.unit (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R))))
          x).ringCatSheaf)).H1 = g)
    (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover) :
    (Module.finrank k ↥(𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ D.idealModule))).H0 : ℤ) -
      Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ D.idealModule))).H1 = 1 := by
  have baseEq : (𝟙 _ ≫ ε.val) ≫ c = 𝟙 _ := by rw [Category.id_comp, ε.property]
  let P := RelEffCartierDiv.ofPoint c (𝟙 _ ≫ ε.val) baseEq
  have inside : P.SupportedIn U :=
    RelEffCartierDiv.supportedIn_ofPoint _ baseEq U fun z => hεU ⟨z, rfl⟩
  refine (differenceOnFibre x (fun V => (supportedDegree x U P inside V).pow r)
    (supportedDegree x U D hDU) 𝒲).trans ?_
  unfold Scheme.TwoAffineOpenCover.eulerNumber
  erw [hH0 𝒲, hg 𝒲]
  simp only [Nat.cast_one, mul_one]
  omega

end AlgebraicGeometry.RelPicard
