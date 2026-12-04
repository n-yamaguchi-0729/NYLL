/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperFieldBaseChange
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.CharacteristicPrimarySpecialization

/-! # Invariance of characteristic-primary specialization under arithmetic conjugation -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Arithmetic conjugation on the generic fibre induces inner conjugation
after the literal total-space specialization. The actual primary quotient
of the closed fibre therefore gives equal classes. -/
theorem properCompleteGeometricSpecialization_primary_of_arithmetic_conjugate
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]
    {k F K Ωη Ωs : Type u} [Field k] [IsSepClosed k] [Field F] [Field K]
    [Field Ωη] [Field Ωs]
    (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (ηF : Spec (.of F) ⟶ Spec (.of R)) (η : Spec (.of K) ⟶ Spec (.of R))
    (ιη : F →+* K) (hη : η = Spec.map (CommRingCat.ofHom ιη) ≫ ηF)
    (yη : Spec (.of Ωη) ⟶ Limits.pullback f η) (ys : Spec (.of Ωs) ⟶ Limits.pullback f s)
    (t : fiber (yη ≫ pullback.fst f η) ≅ fiber (ys ≫ pullback.fst f s))
    (p : ℕ) [Fact p.Prime]
    (a b : π₁ᵉᵗ(yη)) :
    let q := fieldBaseChangeMap f ηF η ιη hη
    let sp : π₁ᵉᵗ(yη) →ₜ* π₁ᵉᵗ(ys) :=
      properCompleteGeometricSpecializationHom (K := K) (Ωη := Ωη) (Ωs := Ωs)
        R f s ι hs η yη ys t
    ∀ c : π₁ᵉᵗ(yη ≫ q),
      fundamentalGroupHom q yη b = c * fundamentalGroupHom q yη a * c⁻¹ →
      AbelianProPQuotient.mk p (π₁ᵉᵗ(ys)) (sp b) =
        AbelianProPQuotient.mk p (π₁ᵉᵗ(ys)) (sp a) := by
  intro q sp c hc
  let pr := pullback.fst f ηF
  let z := yη ≫ pullback.fst f η
  have hq : q ≫ pr = pullback.fst f η := fieldBaseChangeMap_fst f ηF η ιη hη
  have hpt : (yη ≫ q) ≫ pr = z :=
    (Category.assoc _ _ _).trans (congrArg (yη ≫ ·) hq)
  let Q := pointedFundamentalGroupHom pr (yη ≫ q) z hpt
  have hQ : Q.comp (fundamentalGroupHom q yη) = fundamentalGroupHom (pullback.fst f η) yη := by
    have h := pointedFundamentalGroupHom_comp q pr yη (yη ≫ q) z rfl hpt
    have hcanon (m : Limits.pullback f η ⟶ X) (hm : m = pullback.fst f η)
        (hp : yη ≫ m = z) :
        pointedFundamentalGroupHom m yη z hp = fundamentalGroupHom (pullback.fst f η) yη := by
      subst m
      rfl
    exact h.trans (hcanon (q ≫ pr) hq _)
  let E := fundamentalGroupEquivProperCompleteGeometricClosedFiber R f s ι hs ys
  let B := (AbelianProPQuotient.mk p (π₁ᵉᵗ(ys))).comp
    ((ContinuousMonoidHom.toContinuousMonoidHom E.symm).comp
      ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp Q))
  have hlit (v : π₁ᵉᵗ(yη)) :
      B (fundamentalGroupHom q yη v) = AbelianProPQuotient.mk p (π₁ᵉᵗ(ys)) (sp v) := by
    change AbelianProPQuotient.mk p (π₁ᵉᵗ(ys))
        (E.symm (continuousConjAut t (Q (fundamentalGroupHom q yη v)))) = _
    exact congrArg
      (fun w => AbelianProPQuotient.mk p (π₁ᵉᵗ(ys)) (E.symm (continuousConjAut t w)))
      (DFunLike.congr_fun hQ v)
  rw [← hlit b, ← hlit a, hc, map_mul, map_mul, map_inv,
    mul_comm (B c) (B (fundamentalGroupHom q yη a)), mul_inv_cancel_right]

end AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Tame

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable (R : Type) [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
  {X : Scheme} (f : X ⟶ Spec (.of R)) [IsProper f] [SmoothOfRelativeDimension 1 f]
  {k K Ωη F E : Type} [Field k] [IsAlgClosed k] [Field K] [CharZero K]
  [Field Ωη] [IsSepClosed Ωη] [Field F] [Algebra k F] [Field E]
  (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  (ηE : Spec (.of E) ⟶ Spec (.of R)) (η : Spec (.of K) ⟶ Spec (.of R))
  (ιη : E →+* K) (hηE : η = Spec.map (CommRingCat.ofHom ιη) ≫ ηE)
  {Uη Uₛ : Scheme} [IsIntegral Uη] [IsIntegral Uₛ] [IsNormalIntegral Uₛ] [IsLocallyNoetherian Uₛ]
  [IsIntegral (Limits.pullback f η)]
  (jη : Uη ⟶ Limits.pullback f η) [IsOpenImmersion jη]
  (xη : Spec (.of Ωη) ⟶ Uη)
  (M : CurveModel k F) [IsNormalIntegral M.C] (eₛ : M.C ≅ Limits.pullback f s)
  (jₛ : Uₛ ⟶ M.C) [IsOpenImmersion jₛ] [QuasiCompact jₛ] [QuasiSeparated jₛ]
  (p : ℕ) [Fact p.Prime] [CharP k p]
  (yη : Spec (.of Ωη) ⟶ Limits.pullback f η)
  (yₛ : Spec (.of (SeparableClosure Uₛ.functionField)) ⟶ Limits.pullback f s)
  (hη : xη ≫ jη = yη) (hₛ : (characteristicPrimaryGenericPoint Uₛ ≫ jₛ) ≫ eₛ.hom = yₛ)
  (t : fiber (yη ≫ pullback.fst f η) ≅ fiber (yₛ ≫ pullback.fst f s))

local notation "T" => π₁ᵗ(pullback.snd f η, jη, xη)

/-- The original tame-primary specialization is invariant under conjugation
by an actual arithmetic lift on the proper generic fibre. -/
theorem characteristicPrimarySpecialization_mk_of_arithmetic_conjugate (a b : T) :
    let old := (tameProjectionEquivOfCharZero (pullback.snd f η) jη xη).symm
    let toProper := pointedFundamentalGroupHom jη xη yη hη
    let q := fieldBaseChangeMap f ηE η ιη hηE
    ∀ c : π₁ᵉᵗ(yη ≫ q),
      fundamentalGroupHom q yη (toProper (old b)) =
        c * fundamentalGroupHom q yη (toProper (old a)) * c⁻¹ →
      characteristicPrimarySpecialization R f s ι hs η jη xη M eₛ jₛ p
          yη yₛ hη hₛ t (AbelianProPQuotient.mk p T b) =
        characteristicPrimarySpecialization R f s ι hs η jη xη M eₛ jₛ p
          yη yₛ hη hₛ t (AbelianProPQuotient.mk p T a) := by
  intro old toProper q c hc
  let sp := properCompleteGeometricSpecializationHom R f s ι hs η yη yₛ t
  let zₛ : Spec (.of (SeparableClosure Uₛ.functionField)) ⟶ M.C :=
    characteristicPrimaryGenericPoint Uₛ ≫ jₛ
  have hp : yₛ ≫ eₛ.inv = zₛ :=
    (congrArg (· ≫ eₛ.inv) hₛ.symm).trans
      ((Category.assoc zₛ eₛ.hom eₛ.inv).trans
        ((congrArg (zₛ ≫ ·) eₛ.hom_inv_id).trans (Category.comp_id zₛ)))
  let new := pointedFundamentalGroupHom eₛ.inv yₛ zₛ hp
  let ep := (tameCharacteristicPrimaryCompactificationEquiv M jₛ p).symm
  have hsp := properCompleteGeometricSpecialization_primary_of_arithmetic_conjugate
    R f s ι hs ηE η ιη hηE yη yₛ t p (toProper (old a)) (toProper (old b)) c hc
  have hpresent (d : T) :
      characteristicPrimarySpecialization R f s ι hs η jη xη M eₛ jₛ p
          yη yₛ hη hₛ t (AbelianProPQuotient.mk p T d) =
        ep (AbelianProPQuotient.map p new
          (AbelianProPQuotient.mk p (π₁ᵉᵗ(yₛ)) (sp (toProper (old d))))) := by
    change ep (AbelianProPQuotient.map p (new.comp (sp.comp
      (toProper.comp (ContinuousMonoidHom.toContinuousMonoidHom old))))
      (AbelianProPQuotient.mk p T d)) = _
    rw [AbelianProPQuotient.map_apply_mk, AbelianProPQuotient.map_apply_mk]
    rfl
  rw [hpresent a, hpresent b, hsp]

end EtaleFundamentalGroups.Tame
