/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.ArithmeticCup
import Nyll.JannsenWingberg.Cohomology.HeisenbergCup
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalCohomologicalDimension
import Nyll.GaloisCohomology.Topology.HomogeneousContinuousCochainsFunctor
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination

/-! # The actual local mod-`p` cup pairing with Kummer trace -/

public section

open CategoryTheory CategoryTheory.Limits ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTheory.Brauer ContinuousCohomology KummerTheory LocalFieldTheory TopRep
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

noncomputable section

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact
attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

section Coefficients

variable (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local notation "F" => trivialZModPLifted p G
local notation "I" => trivialIntegralZModPLifted p G

private abbrev forgetCochainScalars (R : Type) [Ring R] [TopologicalSpace R] :
    TopModuleCat.{u} R ⥤ AddCommGrpCat.{u} :=
  forget₂ (TopModuleCat.{u} R) (ModuleCat.{u} R) ⋙
    forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}

private def modPIntegralShortComplexIso :
    (((homogeneousCochains F).sc' 1 2 3).map (forgetCochainScalars (ZMod p))) ≅
      (((homogeneousCochains I).sc' 1 2 3).map (forgetCochainScalars ℤ)) :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) rfl rfl

private def modPIntegralMappedShortComplexIso :
    ((homogeneousCochains F).sc 2).map (forgetCochainScalars (ZMod p)) ≅
      ((homogeneousCochains I).sc 2).map (forgetCochainScalars ℤ) := by
  let eF := (homogeneousCochains F).isoSc' 1 2 3
    (CochainComplex.prev_nat_succ 1) (CochainComplex.next ℕ 2)
  let eI := (homogeneousCochains I).isoSc' 1 2 3
    (CochainComplex.prev_nat_succ 1) (CochainComplex.next ℕ 2)
  exact (forgetCochainScalars (ZMod p)).mapShortComplex.mapIso eF ≪≫
    modPIntegralShortComplexIso p G ≪≫ (forgetCochainScalars ℤ).mapShortComplex.mapIso eI.symm

/-- Viewing the same lifted coefficient additively identifies mod-`p` degree-two
continuous cohomology with its integral-coefficient presentation. -/
noncomputable def modPIntegralH2AddEquiv :
    continuousCohomologyZModPLifted p G 2 ≃+ continuousCohomology 2 I := by
  let CF := homogeneousCochains F
  let CI := homogeneousCochains I
  let FF : TopModuleCat.{u} (ZMod p) ⥤ AddCommGrpCat.{u} := forgetCochainScalars (ZMod p)
  let FI : TopModuleCat.{u} ℤ ⥤ AddCommGrpCat.{u} := forgetCochainScalars ℤ
  let e := modPIntegralMappedShortComplexIso p G
  exact (((CF.sc 2).mapHomologyIso FF).symm ≪≫ ShortComplex.homologyMapIso e ≪≫
    (CI.sc 2).mapHomologyIso FI).addCommGroupIsoToAddEquiv

private theorem forgetMapHomologyIso_π {C : Type*} [Category C] [HasZeroMorphisms C]
    (S : ShortComplex C) (L : C ⥤ AddCommGrpCat.{u}) [L.PreservesZeroMorphisms]
    [S.HasHomology] [(S.map L).HasHomology] [L.PreservesLeftHomologyOf S] :
    (S.map L).homologyπ ≫ (S.mapHomologyIso L).hom =
      (S.mapCyclesIso L).hom ≫ L.map S.homologyπ := by
  let h := S.homologyData.left
  erw [h.mapHomologyIso_eq, h.mapCyclesIso_eq]
  change ((S.map L).homologyπ ≫ (h.map L).homologyIso.hom) ≫ L.map h.homologyIso.inv =
    (h.map L).cyclesIso.hom ≫ (L.map h.cyclesIso.inv ≫ L.map S.homologyπ)
  rw [(h.map L).homologyπ_comp_homologyIso_hom]
  erw [Category.assoc, cancel_epi]
  change L.map h.π ≫ L.map h.homologyIso.inv = L.map h.cyclesIso.inv ≫ L.map S.homologyπ
  simpa only [L.map_comp] using congrArg (fun k => L.map k) h.π_comp_homologyIso_inv

/-- The canonical additive comparison leaves every homogeneous cocycle value unchanged. -/
theorem modPIntegralH2AddEquiv_exists_representative (z : cocycles (trivialZModPLifted p G) 2) :
    ∃ w : cocycles (trivialIntegralZModPLifted p G) 2,
      (∀ g₀ g₁ g₂ : G, ((homogeneousCochains I).iCycles 2 w).val g₀ g₁ g₂ =
        ((homogeneousCochains F).iCycles 2 z).val g₀ g₁ g₂) ∧
      modPIntegralH2AddEquiv p G (π (trivialZModPLifted p G) 2 z) =
        π (trivialIntegralZModPLifted p G) 2 w := by
  let CF := homogeneousCochains F
  let CI := homogeneousCochains I
  let SF := CF.sc 2
  let SI := CI.sc 2
  let FF := forgetCochainScalars (ZMod p)
  let FI := forgetCochainScalars ℤ
  let e := modPIntegralMappedShortComplexIso p G
  let z₀ := (SF.mapCyclesIso FF).inv z
  let w₀ := ShortComplex.cyclesMap e.hom z₀
  let w₁ := (SI.mapCyclesIso FI).hom w₀
  have hz : (SF.mapHomologyIso FF).inv (π F 2 z) = (SF.map FF).homologyπ z₀ := by
    apply (ConcreteCategory.bijective_of_isIso (SF.mapHomologyIso FF).hom).1
    rw [Iso.inv_hom_id_apply]
    have hn := ConcreteCategory.congr_hom (forgetMapHomologyIso_π SF FF) z₀
    change (SF.mapHomologyIso FF).hom ((SF.map FF).homologyπ z₀) =
      (FF.map SF.homologyπ) ((SF.mapCyclesIso FF).hom z₀) at hn
    rw [show (SF.mapCyclesIso FF).hom z₀ = z from Iso.inv_hom_id_apply _ _] at hn
    exact hn.symm
  have he : (ShortComplex.homologyMapIso e).hom ((SF.map FF).homologyπ z₀) =
      (SI.map FI).homologyπ w₀ :=
    ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality e.hom) z₀
  have hw : (SI.mapHomologyIso FI).hom ((SI.map FI).homologyπ w₀) = π I 2 w₁ :=
    ConcreteCategory.congr_hom (forgetMapHomologyIso_π SI FI) w₀
  have hI := ConcreteCategory.congr_hom (SI.mapCyclesIso_hom_iCycles FI) w₀
  have hMid := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i e.hom) z₀
  have hF := ConcreteCategory.congr_hom (SF.mapCyclesIso_hom_iCycles FF) z₀
  change (FI.map SI.iCycles) w₁ = (SI.map FI).iCycles w₀ at hI
  change (SI.map FI).iCycles w₀ = e.hom.τ₂ ((SF.map FF).iCycles z₀) at hMid
  change (FF.map SF.iCycles) ((SF.mapCyclesIso FF).hom z₀) = (SF.map FF).iCycles z₀ at hF
  rw [show (SF.mapCyclesIso FF).hom z₀ = z from Iso.inv_hom_id_apply _ _] at hF
  have hτ (x : FF.obj SF.X₂) : e.hom.τ₂ x = x := rfl
  have hco := hI.trans (hMid.trans (congrArg e.hom.τ₂ hF.symm))
  rw [hτ] at hco
  refine ⟨w₁, fun g₀ g₁ g₂ => ?_, ?_⟩
  · exact congrArg (fun c : FI.obj SI.X₂ => c.val g₀ g₁ g₂) hco
  · change (SI.mapHomologyIso FI).hom ((ShortComplex.homologyMapIso e).hom
      ((SF.mapHomologyIso FF).inv (π F 2 z))) = π I 2 w₁
    rw [hz, he, hw]

end Coefficients

section CoefficientMap

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A map of integral coefficients acts on a represented cohomology class by its
induced cocycle map. -/
theorem integralCoefficient_map_π {X Y : TopRep.{u} ℤ G}
    (φ : TopRep.res (ContinuousMonoidHom.id G) X ⟶ Y) (i : ℕ) (v : cocycles X i) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) φ i (π X i v) =
      π Y i (cocyclesMap (ContinuousMonoidHom.id G) φ i v) :=
  ConcreteCategory.congr_hom (π_map (ContinuousMonoidHom.id G) φ i) v

end CoefficientMap

section CharacterRepresentation

variable (p : ℕ) {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local notation "Z" => trivialIntegralZModPLifted p G
local notation "H" => ContinuousH1ZMod (p := p) (G := G)

private theorem integralCharacterCocycle_value (a : H) (g h : G) :
    ((homogeneousCochains Z).iCycles 1 (characterCrossedHom a).toCocycle).val g h =
      ULift.up (a (Additive.ofMul (g⁻¹ * h))) := by
  rw [CrossedHom.iCycles_toCocycle, CrossedHom.homogeneous_apply]
  apply ULift.ext
  change a (Additive.ofMul h) - a (Additive.ofMul g) = a (-(Additive.ofMul g) + Additive.ofMul h)
  rw [map_add, map_neg, neg_add_eq_sub]

variable [LocallyCompactSpace G]

/-- The degree-one class of a character maps by applying the coefficient morphism to
its original homogeneous increments. -/
theorem mapped_integralCharacterCocycle_value {M : TopRep.{u} ℤ G}
    (φ : TopRep.res (ContinuousMonoidHom.id G) Z ⟶ M)
    (a : H) (g h : G) :
    ((homogeneousCochains M).iCycles 1
      (cocyclesMap (ContinuousMonoidHom.id G) φ 1 (characterCrossedHom a).toCocycle)).val g h =
        φ (ULift.up (a (Additive.ofMul (g⁻¹ * h)))) := by
  change resolutionTupleHomeomorph G M 2 ((homogeneousCochains M).iCycles 1
    (cocyclesMap (ContinuousMonoidHom.id G) φ 1 (characterCrossedHom a).toCocycle)).val ![g, h] = _
  rw [cochainOfMappedCocycle, resolutionTupleHomeomorph_cochainsMap]
  exact congrArg φ (integralCharacterCocycle_value p a g h)

end CharacterRepresentation

section Alternating

open ClassFieldTower.ProP.FreeProPH2Cocycle

variable {p : ℕ} [Fact p.Prime]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- For odd `p` a continuous mod-`p` character has zero cup with itself. -/
theorem modPCharacter_selfCup_eq_zero (hp2 : p ≠ 2)
    (a : ContinuousH1ZMod (p := p) (G := G)) :
    continuousH1CupProductLifted (p := p) (G := G) a a = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h)
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left (Fact.out : p.Prime).ne_one)
  let b : C(G, ULift.{u} (ZMod p)) := ⟨fun g => ULift.up ((2 : ZMod p)⁻¹ *
    a (Additive.ofMul g) ^ 2), by
      let f : ZMod p → ULift.{u} (ZMod p) := fun x => ULift.up ((2 : ZMod p)⁻¹ * x ^ 2)
      exact (continuous_of_discreteTopology : Continuous f).comp a.continuous_toFun⟩
  let z := continuousH1CupHomogeneousTwoCocycleLifted a a
  have hb (g h : G) : b (g * h) = b g + b h + normalizedCocycle z g h := by
    apply ULift.ext
    change (2 : ZMod p)⁻¹ * a (Additive.ofMul (g * h)) ^ 2 =
      (2 : ZMod p)⁻¹ * a (Additive.ofMul g) ^ 2 +
      (2 : ZMod p)⁻¹ * a (Additive.ofMul h) ^ 2 + (normalizedCocycle z g h).down
    rw [normalizedCocycle_cup_down]
    rw [show a (Additive.ofMul (g * h)) = a (Additive.ofMul g) + a (Additive.ofMul h) from
      map_add a (Additive.ofMul g) (Additive.ofMul h)]
    linear_combination
      (inv_mul_cancel₀ h2) * (a (Additive.ofMul g) * a (Additive.ofMul h))
  let C := trivialZModPCochainsLifted p G
  let c := homogeneousPrimitive z b
  have hcz : (C.toCycles 1 2).hom c = z := by
    apply topModule_mono_injective_lifted (C.iCycles 2)
    calc
      (C.iCycles 2).hom ((C.toCycles 1 2).hom c) = (C.d 1 2).hom c :=
        ConcreteCategory.congr_hom (C.toCycles_i 1 2) c
      _ = (C.iCycles 2).hom z := homogeneousPrimitive_boundary z b hb
  change (C.homologyπ 2).hom z = 0
  rw [← hcz]
  exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ 1 2) c

end Alternating

section LocalField

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime]

local notation "Γabs" => Gal(SeparableClosure K/K)
local notation "H" => ContinuousH1ZMod (p := p) (G := Γabs)

/-- The primitive root identifies actual mod-`p` degree-two cohomology
with the Kummer coefficient before applying the local invariant. -/
noncomputable def modPH2TraceAtPrimitiveRoot (hpK : (p : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    continuousCohomologyZModPLifted p Γabs 2 ≃+ ZMod p := by
  let F := homogeneousContinuousCochainsFunctorOver ℤ Γabs ⋙
    HomologicalComplex.homologyFunctor (TopModuleCat.{u} ℤ) (ComplexShape.up ℕ) 2 ⋙
      forgetCochainScalars ℤ
  let e := (F.mapIso (primitiveKummerTrivialIso K p hζ)).addCommGroupIsoToAddEquiv
  exact (modPIntegralH2AddEquiv p Γabs).trans
    (e.trans (localKummerTrace K ⟨p, (Fact.out : p.Prime).pos⟩ hpK))

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem modPCup_integral_representative (a b : H) :
    ∃ z : cocycles (trivialIntegralZModPLifted p Γabs) 2,
      (∀ g h k : Γabs,
        ((homogeneousCochains (trivialIntegralZModPLifted p Γabs)).iCycles 2 z).val g h k =
          ULift.up (a (Additive.ofMul (g⁻¹ * h)) * b (Additive.ofMul (h⁻¹ * k)))) ∧
      modPIntegralH2AddEquiv p Γabs (continuousH1CupProductLifted (p := p) (G := Γabs) a b) =
        π (trivialIntegralZModPLifted p Γabs) 2 z := by
  obtain ⟨z, hz, hc⟩ := modPIntegralH2AddEquiv_exists_representative p Γabs
    (continuousH1CupHomogeneousTwoCocycleLifted a b)
  refine ⟨z, fun g h k => ?_, hc⟩
  rw [hz, iCycles_continuousH1CupHomogeneousTwoCocycleLifted]
  exact continuousH1CupHomogeneousTwoCochainLifted_apply a b g h k

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem map_cyclicCoefficient_mul
    (φ : TopRep.res (ContinuousMonoidHom.id Γabs) (trivialIntegralZModPLifted p Γabs) ⟶
      separableMuTopRep K p) (r s : ZMod p) :
    φ (ULift.up (r * s)) = kummerScalarPairing K p (ULift.up r) (φ (ULift.up s)) := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective r
  rw [kummerScalarPairing_intCast]
  let f : ULift.{u} (ZMod p) →ₗ[ℤ] separableMuTopRep K p := φ.hom.toLinearMap
  change f (ULift.up ((n : ZMod p) * s)) = n • f (ULift.up s)
  rw [← map_zsmul f]
  apply congrArg f
  apply ULift.ext
  change (n : ZMod p) * s = n • s
  rw [zsmul_eq_mul]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem mapped_integralCupCocycle_eq_kummerCup
    (φ : TopRep.res (ContinuousMonoidHom.id Γabs) (trivialIntegralZModPLifted p Γabs) ⟶
      separableMuTopRep K p)
    (a b : H) (z : cocycles (trivialIntegralZModPLifted p Γabs) 2)
    (hz : ∀ g h k : Γabs,
      ((homogeneousCochains (trivialIntegralZModPLifted p Γabs)).iCycles 2 z).val g h k =
        ULift.up (a (Additive.ofMul (g⁻¹ * h)) * b (Additive.ofMul (h⁻¹ * k)))) :
    let idG := ContinuousMonoidHom.id Γabs
    cocyclesMap idG φ 2 z =
      cupOneOneCocycle (kummerScalarPairing K p) (kummerScalarPairing_continuous K p)
        (kummerScalarPairing_equivariant K p) (characterCrossedHom a).toCocycle
        (cocyclesMap idG φ 1 (characterCrossedHom b).toCocycle) := by
  intro idG
  let M := separableMuTopRep K p
  apply cochain_cocycle_injective M 2
  apply Subtype.ext
  ext g h j
  rw [mappedRelativeCocycle_apply, iCycles_cupOneOneCocycle, cupOneOneCochain_apply]
  change φ (((homogeneousCochains (trivialIntegralZModPLifted p Γabs)).iCycles 2 z).val g h j) =
    kummerScalarPairing K p
      (((homogeneousCochains (trivialIntegralZModPLifted p Γabs)).iCycles 1
        (characterCrossedHom a).toCocycle).val g h)
      (((homogeneousCochains M).iCycles 1
        (cocyclesMap idG φ 1 (characterCrossedHom b).toCocycle)).val h j)
  rw [hz, integralCharacterCocycle_value, mapped_integralCharacterCocycle_value]
  exact map_cyclicCoefficient_mul K p φ _ _

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem integralRepresentative_map_eq_kummerCup
    (φ : TopRep.res (ContinuousMonoidHom.id Γabs) (trivialIntegralZModPLifted p Γabs) ⟶
      separableMuTopRep K p)
    (a b : H) (z : cocycles (trivialIntegralZModPLifted p Γabs) 2)
    (hz : ∀ g h k : Γabs,
      ((homogeneousCochains (trivialIntegralZModPLifted p Γabs)).iCycles 2 z).val g h k =
        ULift.up (a (Additive.ofMul (g⁻¹ * h)) * b (Additive.ofMul (h⁻¹ * k)))) :
    let idG := ContinuousMonoidHom.id Γabs
    ContinuousCohomology.map idG φ 2 (π (trivialIntegralZModPLifted p Γabs) 2 z) =
      cupOneOne (kummerScalarPairing K p) (kummerScalarPairing_continuous K p)
        (kummerScalarPairing_equivariant K p) (integralCharacterClass a)
        (ContinuousCohomology.map idG φ 1 (integralCharacterClass b)) := by
  intro idG
  let Z := trivialIntegralZModPLifted p Γabs
  let M := separableMuTopRep K p
  let k := kummerScalarPairing K p
  let hk := kummerScalarPairing_continuous K p
  let he := kummerScalarPairing_equivariant K p
  let x : cocycles Z 1 := (characterCrossedHom a).toCocycle
  let y : cocycles Z 1 := (characterCrossedHom b).toCocycle
  let y' := cocyclesMap idG φ 1 y
  calc
    _ = π M 2 (cocyclesMap idG φ 2 z) := integralCoefficient_map_π φ 2 z
    _ = π M 2 (cupOneOneCocycle k hk he x y') :=
      congrArg (π M 2) (mapped_integralCupCocycle_eq_kummerCup K p φ a b z hz)
    _ = cupOneOne k hk he (π Z 1 x) (π M 1 y') := (cupOneOne_π k hk he x y').symm
    _ = _ := congrArg (cupOneOne k hk he (π Z 1 x)) (integralCoefficient_map_π φ 1 y).symm

/-- The normalization of the cup trace agrees with the original integral-character
and Kummer cup pairing, using the specified primitive root for the right argument. -/
theorem modPH2TraceAtPrimitiveRoot_cup_eq_kummerPairing (hpK : (p : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (a b : H) :
    modPH2TraceAtPrimitiveRoot K p hpK hζ
      (continuousH1CupProductLifted (p := p) (G := Γabs) a b) =
      primeCharacterKummerPairing K ⟨p, (Fact.out : p.Prime).pos⟩ hpK
        (integralCharacterClass a)
        (ContinuousCohomology.map (ContinuousMonoidHom.id Γabs)
          (primitiveKummerTrivialIso K p hζ).hom 1 (integralCharacterClass b)) := by
  let φ := (primitiveKummerTrivialIso K p hζ).hom
  let idG := ContinuousMonoidHom.id Γabs
  let tr := localKummerTrace K ⟨p, (Fact.out : p.Prime).pos⟩ hpK
  obtain ⟨z, hz, hc⟩ := modPCup_integral_representative K p a b
  change tr (ContinuousCohomology.map idG φ 2
      (modPIntegralH2AddEquiv p Γabs (continuousH1CupProductLifted (p := p) (G := Γabs) a b))) = _
  rw [hc]
  exact congrArg tr (integralRepresentative_map_eq_kummerCup K p φ a b z hz)

/-- Taking the local Kummer trace of the actual cup gives a perfect alternating
pairing on continuous characters, with the stated normalization of the trace. -/
theorem exists_perfectAlternatingCharacterCup [FiniteDimensional (ZMod p) H]
    (hp2 : p ≠ 2) (hpK : (p : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∃ b : H ≃ₗ[ZMod p] (H →ₗ[ZMod p] ZMod p),
      (∀ x y, b x y = modPH2TraceAtPrimitiveRoot K p hpK hζ
        (continuousH1CupProductLifted (p := p) (G := Γabs) x y)) ∧ ∀ x, b x x = 0 := by
  let tr := modPH2TraceAtPrimitiveRoot K p hpK hζ
  let m := tr.toAddMonoidHom.toZModLinearMap p
  let cup := continuousH1CupProductLifted (p := p) (G := Γabs)
  let b : H →ₗ[ZMod p] (H →ₗ[ZMod p] ZMod p) :=
    { toFun := fun x => m.comp (cup x)
      map_add' := fun x y => by
        ext z
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun t x => by
        ext z
        simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hb : Function.Injective b := by
    apply (injective_iff_map_eq_zero b).mpr
    intro x hx
    by_contra h
    obtain ⟨y, hy⟩ := exists_nonzero_characterCup_of_primitiveRoot K p Fact.out hpK hζ x h
    apply hy
    apply tr.injective
    rw [map_zero]
    exact DFunLike.congr_fun hx y
  let e := b.linearEquivOfInjective hb Subspace.dual_finrank_eq.symm
  exact ⟨e, fun _ _ => rfl, fun x => by
    change tr (cup x x) = 0
    rw [modPCharacter_selfCup_eq_zero hp2, map_zero]⟩

end LocalField
end
end JannsenWingberg.Arithmetic
