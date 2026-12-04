/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.UnramifiedCupValuation
public import Nyll.JannsenWingberg.Arithmetic.PrimitiveKummerCharacter
public import Nyll.JannsenWingberg.Arithmetic.FixedFieldResidueInclusion
public import Nyll.JannsenWingberg.Arithmetic.PadicIntrinsicInertia
public import Nyll.JannsenWingberg.Arithmetic.MarkedEvaluationCharacter
public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitValuationLine
import Nyll.JannsenWingberg.Arithmetic.PadicResidueCharacteristic
import Nyll.JannsenWingberg.Tame.TameUnramifiedLine
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Local.LocalIntrinsicUnramifiedH1Line
import Nyll.GaloisCohomology.ProP.PresentationQuotientEquiv

/-! # The unramified cup line at the original open p-adic preimage -/

public section

open CategoryTheory SchemeTheory ClassFieldTheory.Brauer ClassFormation
open ClassFieldTower.Cohomology ClassFieldTower.ProP ClassFieldTower.Martinet.Shafarevich
open ContinuousCohomology KummerTheory LocalClassFieldTheory LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField
open ClassFieldTheory
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

open ArithmeticTame
open ProCGroups.ProC

attribute [local instance] continuousH1ZModModule separableAbsoluteGalois_locallyCompact

section CupTransport

universe u

variable (p : ℕ) [Fact p.Prime] {A B : Type u}
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

private theorem cup_eq_zero_iff_of_equiv (e : A ≃ₜ* B) (k : ZMod p) (hk : k ≠ 0)
    (w : ContinuousH1ZMod (p := p) (G := A))
    (ν c : ContinuousH1ZMod (p := p) (G := B))
    (hν : continuousH1ZModRestriction (p := p) (ContinuousMonoidHom.toContinuousMonoidHom e) ν =
      k • w) :
    continuousH1CupProductLifted (p := p) (G := B) ν c = 0 ↔
      continuousH1CupProductLifted (p := p) (G := A) w
        (continuousH1ZModRestriction (p := p)
          (ContinuousMonoidHom.toContinuousMonoidHom e) c) = 0 := by
  let f : A →ₜ* B := e
  let e₂ := continuousCohomologyZModPLiftedLinearEquiv (p := p) e 2
  let cA := continuousH1ZModRestriction (p := p) f c
  have hMap : e₂ (continuousH1CupProductLifted (p := p) (G := B) ν c) =
      continuousH1CupProductLifted (p := p) (G := A) (k • w) cA :=
    (continuousCohomologyZModPMapLifted_continuousH1Cup (p := p) f ν c).trans
      (congrArg (fun y => continuousH1CupProductLifted (p := p) (G := A) y cA) hν)
  refine (map_eq_zero_iff e₂ e₂.injective).symm.trans ?_
  rw [hMap, map_smul, LinearMap.smul_apply, smul_eq_zero_iff_right hk]

end CupTransport

section LocalField

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] (p : ℕ) [Fact p.Prime]

local notation "ΓL" => Gal(SeparableClosure L/L)
local notation "HL" => ContinuousH1ZMod (p := p) (G := ΓL)

private theorem localCharacter_eq_nonzero_smul_residueDegree (ν : HL) (a : ΓL)
    (ha : ν (Additive.ofMul a) = 1)
    (hν : ∀ g : ΓL, localResidueDegree L g = 1 → ν (Additive.ofMul g) = 0) :
    ∃ k : ZMod p, k ≠ 0 ∧ ν = k • localResidueDegreeModPH1 L p := by
  have hU : ν ∈ localIntrinsicUnramifiedH1 L p := by
    rw [LinearMap.mem_ker]
    apply ContinuousAddMonoidHom.ext
    intro x
    exact hν x.toMul.1 x.toMul.2
  obtain ⟨k, hk⟩ := localIntrinsicUnramifiedH1_eq_smul L p ν hU
  refine ⟨k, ?_, hk⟩
  intro hzero
  have h0 : ν = 0 := hk.trans (hzero ▸ zero_smul _ _)
  have h := congrArg (fun c : HL => c (Additive.ofMul a)) h0
  exact zero_ne_one (h.symm.trans ha)

private theorem residueDegreeCup_eq_zero_iff_principalUnits [CharP 𝓀[L] p]
    (hpL : (p : L) ≠ 0) {ζ : L} (hζ : IsPrimitiveRoot ζ p) (v : HL) (x : Lˣ)
    (hx : primitiveKummerClassOfCharacter L p hζ v =
      separableKummerH1Class L ⟨p, (Fact.out : p.Prime).pos⟩ hpL x) :
    let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
    continuousH1CupProductLifted (p := p) (G := ΓL) (localResidueDegreeModPH1 L p) v = 0 ↔
      powerClass L n x ∈ (fieldPrincipalUnits L 1).map (powerClass L n) := by
  intro n
  let : Fact (n : ℕ).Prime := inferInstanceAs (Fact p.Prime)
  let : CharP 𝓀[L] (n : ℕ) := inferInstanceAs (CharP 𝓀[L] p)
  let tr := modPH2TraceAtPrimitiveRoot L p hpL hζ
  have hVal := modPH2TraceAtPrimitiveRoot_residueDegree_cup_eq_zero_iff_dvd_valuation
    L p hpL hζ x v hx
  have hUnits := powerClass_mem_map_fieldPrincipalUnits_one_iff_dvd_valuation L n x
  exact (map_eq_zero_iff tr tr.injective).symm.trans (hVal.trans hUnits.symm)

end LocalField

variable (p : ℕ) [Fact p.Prime]

local notation "K" => ℚ_[p]
local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)
local notation "R" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ω)
local notation "H[" U "]" => ContinuousH1ZMod (p := p) (G := U)

local instance markedUnramifiedAbsoluteIsTopologicalGroup (L : Type*) [Field L] :
    IsTopologicalGroup Gal(SeparableClosure L/L) :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp L (SeparableClosure L)))

local instance markedUnramifiedSubgroupIsTopologicalGroup (L : Type*) [Field L]
    (U : OpenSubgroup Gal(SeparableClosure L/L)) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

private theorem fixedFieldAbsoluteEquiv_intrinsicUnramified_eq_smul
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    (U : OpenSubgroup Gal(SeparableClosure L/L)) (ν : H[U]) (a : U)
    (ha : ν (Additive.ofMul a) = 1)
    (hν : ∀ g : U, localResidueDegree L g.1 = 1 → ν (Additive.ofMul g) = 0) :
    let E := IntermediateField.fixedField U.toSubgroup
    ∀ (hFinite : FiniteDimensional L E) (hFix : E.fixingSubgroup = U.toSubgroup),
      let _ : FiniteDimensional L E := hFinite
      let _ : TopologicalSpace E :=
        (finiteExtensionSpectralNormedField L E).toUniformSpace.toTopologicalSpace
      let _ : ValuativeRel E := finiteExtensionSpectralValuativeRel L E
      let _ : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField L E
      let _ : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
      let A := fixedFieldAbsoluteEquiv L U E hFix
      ∃ k : ZMod p, k ≠ 0 ∧
        continuousH1ZModRestriction (p := p) (ContinuousMonoidHom.toContinuousMonoidHom A) ν =
          k • localResidueDegreeModPH1 E p := by
  intro E hFinite hFix instFinite instTopology instVal instLocal instAlgebra A
  let f : Gal(SeparableClosure E/E) →ₜ* U := A
  let νE := continuousH1ZModRestriction (p := p) f ν
  have heval : νE (Additive.ofMul (A.symm a)) = 1 := by
    change ν (Additive.ofMul (A (A.symm a))) = 1
    exact (congrArg (fun g : U => ν (Additive.ofMul g)) (A.apply_symm_apply a)).trans ha
  apply localCharacter_eq_nonzero_smul_residueDegree E p νE (A.symm a) heval
  intro x hx
  change ν (Additive.ofMul (A x)) = 0
  exact hν (A x) (fixedFieldAbsoluteEquiv_localResidueDegree_eq_one L U hFinite hFix x hx)

/-- Under the original fixed-field equivalence, any nonzero tame unramified
character lies on the intrinsic residue-degree line. -/
theorem fixedFieldAbsoluteEquiv_unramified_eq_smul (Q : Ideal R) [Q.IsMaximal]
    (U : OpenSubgroup Γ) (ν : H[U]) (a : U) (ha : ν (Additive.ofMul a) = 1)
    (hν : ∀ g : U, padicTameDegree p Q (padicTameProjection p Q g.1) = 1 →
      ν (Additive.ofMul g) = 0) :
    let E := IntermediateField.fixedField U.toSubgroup
    ∀ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
      letI : FiniteDimensional K E := hFinite
      letI : NontriviallyNormedField E := finiteExtensionSpectralNormedField K E
      letI : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
      letI : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
      letI : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
      let A := fixedFieldAbsoluteEquiv K U E hFix
      ∃ k : ZMod p, k ≠ 0 ∧
        continuousH1ZModRestriction (p := p) (ContinuousMonoidHom.toContinuousMonoidHom A) ν =
          k • localResidueDegreeModPH1 E p := by
  intro E hFinite hFix A
  let : FiniteDimensional K E := hFinite
  let : NontriviallyNormedField E := finiteExtensionSpectralNormedField K E
  let : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
  let : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  exact fixedFieldAbsoluteEquiv_intrinsicUnramified_eq_smul p K U ν a ha
    (fun g hg => hν g
      (padicTameDegree_projection_eq_one_of_localResidueDegree_eq_one p Q g.1 hg)) hFinite hFix

/-- The original native tame degree identifies the nonzero unramified character
with the intrinsic residue-degree line of the same actual fixed field. -/
theorem fixedFieldAbsoluteEquiv_localUnramified_eq_smul
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    (Q : Ideal (normalizationCommAlgCat 𝒪[L] (SeparableClosure L)).carrier) [Q.IsMaximal] :
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[L] (SeparableClosure L)).carrier :=
      localNormalization_isLocalRing L (SeparableClosure L)
    let _ : Fintype 𝓀[L] := Fintype.ofFinite 𝓀[L]
    ∀ (U : OpenSubgroup Gal(SeparableClosure L/L)) (ν : H[U]) (a : U),
      ν (Additive.ofMul a) = 1 →
      (∀ g : U, LocalTame.degree 𝒪[L] L (SeparableClosure L) Q
        (LocalTame.projection 𝒪[L] L (SeparableClosure L) Q g.1) = 1 →
          ν (Additive.ofMul g) = 0) →
      let E := IntermediateField.fixedField U.toSubgroup
      ∀ (hFinite : FiniteDimensional L E) (hFix : E.fixingSubgroup = U.toSubgroup),
        let _ : FiniteDimensional L E := hFinite
        let _ : TopologicalSpace E :=
          (finiteExtensionSpectralNormedField L E).toUniformSpace.toTopologicalSpace
        let _ : ValuativeRel E := finiteExtensionSpectralValuativeRel L E
        let _ : IsNonarchimedeanLocalField E :=
          finiteExtensionSpectralIsNonarchimedeanLocalField L E
        let _ : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
        let A := fixedFieldAbsoluteEquiv L U E hFix
        ∃ k : ZMod p, k ≠ 0 ∧
          continuousH1ZModRestriction (p := p) (ContinuousMonoidHom.toContinuousMonoidHom A) ν =
            k • localResidueDegreeModPH1 E p := by
  intro instLocalBase instResidue U ν a ha hν E hFinite hFix
    instFinite instTopology instVal instLocal instAlgebra A
  exact fixedFieldAbsoluteEquiv_intrinsicUnramified_eq_smul p L U ν a ha
    (fun g hg => hν g
      (localTameDegree_projection_eq_one_of_localResidueDegree_eq_one L Q g.1 hg)) hFinite hFix

/-- On the actual open preimage the unramified cup annihilates precisely the
Kummer classes in the image of the first principal-unit subgroup. -/
theorem fixedFieldAbsoluteEquiv_unramified_cup_eq_zero_iff_principalUnits
    (Q : Ideal R) [Q.IsMaximal] (U : OpenSubgroup Γ) (ν : H[U]) (a : U)
    (ha : ν (Additive.ofMul a) = 1)
    (hν : ∀ g : U, padicTameDegree p Q (padicTameProjection p Q g.1) = 1 →
      ν (Additive.ofMul g) = 0) (c : H[U]) :
    let E := IntermediateField.fixedField U.toSubgroup
    ∀ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
      letI : FiniteDimensional K E := hFinite
      letI : NontriviallyNormedField E := finiteExtensionSpectralNormedField K E
      letI : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
      letI : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
      letI : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
      let A := fixedFieldAbsoluteEquiv K U E hFix
      let f := ContinuousMonoidHom.toContinuousMonoidHom A
      let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
      letI : CommGroup (PowerClassGroup E n) := instCommGroupPowerClassGroup E n
      ∀ {ζ : E} (hζ : IsPrimitiveRoot ζ p) (x : Eˣ),
        primitiveKummerClassOfCharacter E p hζ (continuousH1ZModRestriction (p := p) f c) =
          separableKummerH1Class E n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) x →
        (continuousH1CupProductLifted (p := p) (G := U) ν c = 0 ↔
          powerClass E n x ∈ (fieldPrincipalUnits E 1).map (powerClass E n)) := by
  intro E hFinite hFix A f n ζ hζ x hx
  let : FiniteDimensional K E := hFinite
  let : NontriviallyNormedField E := finiteExtensionSpectralNormedField K E
  let : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
  let : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  let : Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension K E
  let : CharP 𝓀[E] p := charP_residue_of_padicValuationExtension p E
  obtain ⟨k, hk₀, hk⟩ :=
    fixedFieldAbsoluteEquiv_unramified_eq_smul p Q U ν a ha hν hFinite hFix
  let cE := continuousH1ZModRestriction (p := p) f c
  let w := localResidueDegreeModPH1 E p
  have hpK : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact (cup_eq_zero_iff_of_equiv p A k hk₀ w ν c hk).trans
    (residueDegreeCup_eq_zero_iff_principalUnits E p hpK hζ cE x hx)

/-- For the original p-adic local base, the native unramified cup kernel is
the first principal-unit image under the same fixed-field and root coordinates. -/
theorem fixedFieldAbsoluteEquiv_localUnramified_cup_eq_zero_iff_principalUnits
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation L)]
    (Q : Ideal (normalizationCommAlgCat 𝒪[L] (SeparableClosure L)).carrier) [Q.IsMaximal] :
    let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[L] (SeparableClosure L)).carrier :=
      localNormalization_isLocalRing L (SeparableClosure L)
    let _ : Fintype 𝓀[L] := Fintype.ofFinite 𝓀[L]
    ∀ (U : OpenSubgroup Gal(SeparableClosure L/L)) (ν : H[U]) (a : U),
      ν (Additive.ofMul a) = 1 →
      (∀ g : U, LocalTame.degree 𝒪[L] L (SeparableClosure L) Q
        (LocalTame.projection 𝒪[L] L (SeparableClosure L) Q g.1) = 1 →
          ν (Additive.ofMul g) = 0) →
      ∀ c : H[U],
        let E := IntermediateField.fixedField U.toSubgroup
        ∀ (hFinite : FiniteDimensional L E) (hFix : E.fixingSubgroup = U.toSubgroup),
          let _ : FiniteDimensional L E := hFinite
          let _ : TopologicalSpace E :=
            (finiteExtensionSpectralNormedField L E).toUniformSpace.toTopologicalSpace
          let _ : ValuativeRel E := finiteExtensionSpectralValuativeRel L E
          let _ : IsNonarchimedeanLocalField E :=
            finiteExtensionSpectralIsNonarchimedeanLocalField L E
          let _ : Algebra E (SeparableClosure E) :=
            (separableClosure E (AlgebraicClosure E)).algebra
          let A := fixedFieldAbsoluteEquiv L U E hFix
          let f := ContinuousMonoidHom.toContinuousMonoidHom A
          let n : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
          let _ : CommGroup (PowerClassGroup E n) := instCommGroupPowerClassGroup E n
          ∀ {ζ : E} (hζ : IsPrimitiveRoot ζ p) (x : Eˣ),
            primitiveKummerClassOfCharacter E p hζ
                (continuousH1ZModRestriction (p := p) f c) =
              separableKummerH1Class E n
                (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) x →
            (continuousH1CupProductLifted (p := p) (G := U) ν c = 0 ↔
              powerClass E n x ∈ (fieldPrincipalUnits E 1).map (powerClass E n)) := by
  intro instCharZero instLocalBase instResidue U ν a ha hν c E hFinite hFix
    instFinite instTopology instVal instLocal instAlgebra A f n instPower ζ hζ x hx
  let : CharP 𝓀[L] p := charP_residue_of_padicValuationExtension p L
  let : Valuation.HasExtension (ValuativeRel.valuation L) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension L E
  let : CharP 𝓀[E] p :=
    charP_of_injective_ringHom (algebraMap 𝓀[L] 𝓀[E]).injective p
  obtain ⟨k, hk₀, hk⟩ :=
    fixedFieldAbsoluteEquiv_localUnramified_eq_smul p L Q U ν a ha hν hFinite hFix
  let cE := continuousH1ZModRestriction (p := p) f c
  let w := localResidueDegreeModPH1 E p
  have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact (cup_eq_zero_iff_of_equiv p A k hk₀ w ν c hk).trans
    (residueDegreeCup_eq_zero_iff_principalUnits E p hpE hζ cE x hx)

/-- A character on the marked preimage that kills the same projection kernel
vanishes on its tame degree-zero subgroup. The original section is retained. -/
theorem markedCharacter_eq_zero_of_tameDegree_eq_one
    (q : ℕ) (hpq : p ∣ q) {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (π : G →ₜ* TamePresentation.Carrier q)
    (s : TamePresentation.Carrier q →ₜ* G)
    (hs : π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier q))
    (J : OpenNormalSubgroup (TamePresentation.Carrier q)) :
    let U := (markedPreimage π J).toOpenSubgroup
    ∀ (ν : H[U]),
      (∀ g : U, π (g : G) = 1 → ν (Additive.ofMul g) = 0) →
      ∀ g : U, TamePresentation.degree q (π (g : G)) = 1 →
        ν (Additive.ofMul g) = 0 := by
  intro U ν hWild g hg
  let s₀ : (J : Subgroup (TamePresentation.Carrier q)) →ₜ* U :=
    markedTameSectionRestriction q π s hs J
  let t : (J : Subgroup (TamePresentation.Carrier q)) := ⟨π (g : G), g.2⟩
  obtain ⟨_, _, _, _, ht⟩ := TamePresentation.exists_unramifiedH1Equiv p q hpq J
  have hs₀ : ν (Additive.ofMul (s₀ t)) = 0 :=
    ht t hg (h1OfCharacter ((characterOfH1 ν).comp s₀))
  let x := g * (s₀ t)⁻¹
  have hπx : π (x : G) = 1 := by
    have h : π (s t.1) = π (g : G) := DFunLike.congr_fun hs t.1
    change π ((g : G) * (s t.1)⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hval := hWild x hπx
  change ν (Additive.ofMul (g * (s₀ t)⁻¹)) = 0 at hval
  rw [ofMul_mul, ofMul_inv, map_add, map_neg, hs₀, neg_zero,
    add_zero] at hval
  exact hval

/-- At the original tame preimage, a character killing wild inertia kills every
element of degree zero. This applies to the marked normalized unramified character. -/
theorem padic_markedCharacter_eq_zero_of_degree_eq_one (Q : Ideal R) [Q.IsMaximal]
    (e : TamePresentation.Carrier p ≃ₜ* PadicTameQuotient p Q)
    (he : (padicTameDegree p Q).comp (ContinuousMonoidHom.toContinuousMonoidHom e) =
      TamePresentation.degree p)
    (s : TamePresentation.Carrier p →ₜ* Γ)
    (hs : ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp
      (padicTameProjection p Q)).comp s = ContinuousMonoidHom.id (TamePresentation.Carrier p))
    (J : OpenNormalSubgroup (TamePresentation.Carrier p)) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    let U := (markedPreimage π J).toOpenSubgroup
    ∀ (ν : H[U]),
      (∀ g : U, (g : Γ) ∈ padicWildSubgroup p Q → ν (Additive.ofMul g) = 0) →
      ∀ g : U, padicTameDegree p Q (padicTameProjection p Q g.1) = 1 →
        ν (Additive.ofMul g) = 0 := by
  intro π U ν hWild g hg
  apply markedCharacter_eq_zero_of_tameDegree_eq_one p p dvd_rfl π s hs J ν ?_ g ?_
  · intro x hx
    apply hWild x
    apply (QuotientGroup.eq_one_iff (x : Γ)).mp
    apply e.symm.injective
    exact hx.trans (map_one e.symm).symm
  · have h := DFunLike.congr_fun he (π (g : Γ))
    change padicTameDegree p Q (e (e.symm (padicTameProjection p Q g.1))) =
      TamePresentation.degree p (π (g : Γ)) at h
    exact h.symm.trans ((congrArg (padicTameDegree p Q) (e.apply_symm_apply _)).trans hg)

end JannsenWingberg.Arithmetic
