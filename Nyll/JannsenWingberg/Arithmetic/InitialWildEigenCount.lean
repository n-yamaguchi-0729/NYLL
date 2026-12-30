/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedCoefficientCount
public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteCoefficientCount
public import Nyll.JannsenWingberg.Tame.TameCyclotomicHomCount
public import Nyll.JannsenWingberg.Lifting.FirstWildHom
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.InducedCoefficientEuler
import Nyll.GaloisCohomology.Topology.DiscreteCoefficientQuotient
import Mathlib.Algebra.Module.ZMod

/-! # The arithmetic first wild count as a regular-plus-cyclotomic count -/

public section

noncomputable section

open CategoryTheory ClassFieldTower.ProP SchemeTheory TopRep
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

namespace JannsenWingberg.Arithmetic

open ArithmeticTame CyclotomicMarking

variable (p : ℕ) [Fact p.Prime]

local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/ℚ_[p])
local notation "N" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ωp)
local notation "T" => TamePresentation.Carrier p

/-- The Hom count on the original first wild image equals the cardinality
of the coefficient times that of its cyclotomic eigenvectors. The coefficient
here is an original finite representation of the specified tame level. -/
theorem exists_padicInitialWildHom_count_eq_card_eigenvectors
    (Q : Ideal N) [Q.IsMaximal] (e : T ≃ₜ* PadicTameQuotient p Q)
    (s : T →ₜ* Gp)
    (hs : ((ContinuousMonoidHom.ofClass e.symm).comp
      (padicTameProjection p Q)).comp s = ContinuousMonoidHom.id T)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p) (J : OpenNormalSubgroup T)
    (hJ : J.toSubgroup ≤ ((padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.ofClass e)).toMonoidHom.ker) :
    let π := (ContinuousMonoidHom.ofClass e.symm).comp (padicTameProjection p Q)
    let χ := (padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.ofClass e)
    let χJ := QuotientGroup.lift (J : Subgroup T) χ.toMonoidHom hJ
    let Γ := (markedPreimage π J : Subgroup Gp)
    ∃ F : OpenNormalSubgroup Gp,
      (F : Subgroup Gp) = (closedPowerCommutator p Γ).map Γ.subtype ∧
      ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
        (ρ : Representation (ZMod p) (T ⧸ (J : Subgroup T)) V),
      let q := (quotientProj F).toMonoidHom.domRestrict π.toMonoidHom.ker
      let r := q.rangeRestrict
      Nat.card {f : q.range →* Multiplicative V //
        ∀ t : T, ∀ x : π.toMonoidHom.ker,
          (f (r (MulAut.conjNormal (s t) x))).toAdd = ρ (quotientProj J t) (f (r x)).toAdd} =
        Nat.card V * Nat.card {v : V // ∀ δ, ρ δ v = (χJ δ : ZMod p) • v} := by
  intro π χ χJ Γ
  obtain ⟨F, hF⟩ := exists_openNormal_firstArithmeticLayer p Q e hζ J hJ
  refine ⟨F, hF, ?_⟩
  intro V _ _ _ ρ
  let Δ := T ⧸ (J : Subgroup T)
  let κ : T →ₜ* Δ := quotientProj J
  let : DiscreteTopology Δ := QuotientGroup.discreteTopology J.isOpen
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := discreteTopology_bot _
  let A₀ := discreteCoefficientTopRep ℤ Δ (Rep.of ρ.underlyingIntegral)
  let A := TopRep.res κ.toMonoidHom A₀
  let : Finite A := inferInstanceAs (Finite V)
  let : DiscreteTopology A₀ := discreteCoefficientTopRep_discrete ℤ Δ (Rep.of ρ.underlyingIntegral)
  let : DiscreteTopology A := inferInstanceAs (DiscreteTopology A₀)
  have hA : Continuous (fun ta : T × A => A.ρ ta.1 ta.2) := by
    change Continuous (fun ta : T × A => ρ (κ ta.1) ta.2)
    exact (continuous_of_discreteTopology :
      Continuous (fun da : Δ × A => ρ da.1 da.2)).comp
        (κ.continuous_toFun.prodMap continuous_id)
  have hpp (a : V) : p • a = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have hpA (a : A) : p • a = 0 := hpp a
  have hJρ (t : J.toSubgroup) (a : V) : ρ (κ t.val) a = a := by
    rw [show κ t.val = 1 from quotientProj_eq_one_iff.mpr t.property, map_one, one_apply_eq_self]
  have hJA (t : J.toSubgroup) (a : A) : A.ρ t.val a = a := hJρ t a
  obtain ⟨F', hF', hCount⟩ := exists_padicInitialWildHom_count p Q e s hs hζ J hJ A hA hpA hJA
  have hEq : (F' : Subgroup Gp) = (F : Subgroup Gp) := hF'.trans hF.symm
  have hEq' : F' = F := by
    ext x
    change x ∈ (F' : Subgroup Gp) ↔ x ∈ (F : Subgroup Gp)
    rw [hEq]
  subst F'
  let hκ : Function.Surjective κ := QuotientGroup.mk'_surjective _
  let fEquiv :
      {f : V →+ ZMod p // ∀ t : T, ∀ x : V, f (ρ (κ t) x) = (χ t : ZMod p) * f x} ≃
      {f : V →ₗ[ZMod p] ZMod p // ∀ δ x, f (ρ δ x) = (χJ δ : ZMod p) * f x} :=
    { toFun := fun f => ⟨f.val.toZModLinearMap p, fun δ x => by
        obtain ⟨t, rfl⟩ := hκ δ
        exact f.property t x⟩
      invFun := fun f => ⟨f.val.toAddMonoidHom, fun t x => f.property (κ t) x⟩
      left_inv := fun _ => Subtype.ext (AddMonoidHom.ext fun _ => rfl)
      right_inv := fun _ => Subtype.ext (LinearMap.ext fun _ => rfl) }
  let : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  have hcyc := TamePresentation.card_cyclotomicLinearForms_eq_card_eigenvectors_finiteQuotient
    p κ hκ p dvd_rfl ρ χJ
  exact hCount.trans (congrArg (fun n => Nat.card V * n) ((Nat.card_congr fEquiv).trans hcyc))

open LocalFieldTheory

universe u

/-- The genuine first wild image for a finite p-adic extension has the Hom count
of one regular copy per original field degree and its actual cyclotomic line. -/
theorem exists_padicFiniteExtensionInitialWildHom_count_eq_card_eigenvectors
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [a : Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (q : ℕ) (hpq : p ∣ q) {T₀ : Type u} [Group T₀] [TopologicalSpace T₀]
    (eT : TamePresentation.Carrier q ≃ₜ* T₀)
    (π : Gal(SeparableClosure K/K) →ₜ* T₀) (s : T₀ →ₜ* Gal(SeparableClosure K/K))
    (hs : π.comp s = ContinuousMonoidHom.id T₀)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ p) (χ : T₀ →ₜ* (ZMod p)ˣ)
    (hχ : ∀ g : Gal(SeparableClosure K/K), χ (π g) = hζ.autToPow K g)
    (J : OpenNormalSubgroup T₀) (hJ : J.toSubgroup ≤ χ.toMonoidHom.ker) :
    let χJ := QuotientGroup.lift (J : Subgroup T₀) χ.toMonoidHom hJ
    let Γ := (markedPreimage π J : Subgroup Gal(SeparableClosure K/K))
    ∃ F : OpenNormalSubgroup Gal(SeparableClosure K/K),
      (F : Subgroup Gal(SeparableClosure K/K)) =
        (closedPowerCommutator p Γ).map Γ.subtype ∧
      ∀ (V : Type u) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
        (ρ : Representation (ZMod p) (T₀ ⧸ (J : Subgroup T₀)) V),
      let qF := (quotientProj F).toMonoidHom.domRestrict π.toMonoidHom.ker
      let r := qF.rangeRestrict
      Nat.card {f : qF.range →* Multiplicative V //
        ∀ t : T₀, ∀ x : π.toMonoidHom.ker,
          (f (r (MulAut.conjNormal (s t) x))).toAdd = ρ (quotientProj J t) (f (r x)).toAdd} =
        Nat.card V ^ (@Module.finrank ℚ_[p] K _ _ a.toModule) *
          Nat.card {v : V // ∀ δ, ρ δ v = (χJ δ : ZMod p) • v} := by
  intro χJ Γ
  let : IsTopologicalGroup Gal(SeparableClosure K/K) :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let : IsTopologicalGroup T₀ :=
    Topology.IsInducing.isTopologicalGroup eT.symm eT.symm.toHomeomorph.isInducing
  let : CompactSpace T₀ := eT.toHomeomorph.compactSpace
  obtain ⟨F, hF⟩ := exists_openNormal_firstPadicLayer p K π J
  refine ⟨F, hF, ?_⟩
  intro V _ _ _ ρ
  let Δ := T₀ ⧸ (J : Subgroup T₀)
  let κ : T₀ →ₜ* Δ := quotientProj J
  let : DiscreteTopology Δ := QuotientGroup.discreteTopology J.isOpen
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := discreteTopology_bot _
  let A₀ := discreteCoefficientTopRep ℤ Δ (Rep.of ρ.underlyingIntegral)
  let A := TopRep.res κ.toMonoidHom A₀
  let : Finite A := inferInstanceAs (Finite V)
  let : DiscreteTopology A₀ := discreteCoefficientTopRep_discrete ℤ Δ (Rep.of ρ.underlyingIntegral)
  let : DiscreteTopology A := inferInstanceAs (DiscreteTopology A₀)
  have hA : Continuous (fun ta : T₀ × A => A.ρ ta.1 ta.2) := by
    change Continuous (fun ta : T₀ × A => ρ (κ ta.1) ta.2)
    exact (continuous_of_discreteTopology :
      Continuous (fun da : Δ × A => ρ da.1 da.2)).comp
        (κ.continuous_toFun.prodMap continuous_id)
  have hpp (x : V) : p • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have hpA (x : A) : p • x = 0 := hpp x
  have hJρ (t : J.toSubgroup) (x : V) : ρ (κ t.val) x = x := by
    rw [show κ t.val = 1 from quotientProj_eq_one_iff.mpr t.property, map_one, one_apply_eq_self]
  let action (t : T₀) (x : Multiplicative A) := Multiplicative.ofAdd (A.ρ t x.toAdd)
  have hAction (t : J.toSubgroup) (x : Multiplicative A) : action t.val x = x :=
    congrArg Multiplicative.ofAdd (hJρ t x.toAdd)
  let : Finite (Multiplicative A) := inferInstanceAs (Finite A)
  let : DiscreteTopology (Multiplicative A) := inferInstanceAs (DiscreteTopology A)
  let hWild := firstWildHomEquiv p π s hs J.toSubgroup F hF action hAction
    (fun x => hpA x.toAdd)
  have hCount := card_padicFiniteExtensionTameKernelHom_prime p K q hpq eT π s hs
    hζ χ hχ A hA hpA
  have hκ : Function.Surjective κ := QuotientGroup.mk'_surjective _
  let fEquiv :
      {f : V →+ ZMod p // ∀ t : T₀, ∀ x : V, f (ρ (κ t) x) = (χ t : ZMod p) * f x} ≃
      {f : V →ₗ[ZMod p] ZMod p // ∀ δ x, f (ρ δ x) = (χJ δ : ZMod p) * f x} :=
    { toFun := fun f => ⟨f.val.toZModLinearMap p, fun δ x => by
        obtain ⟨t, rfl⟩ := hκ δ
        exact f.property t x⟩
      invFun := fun f => ⟨f.val.toAddMonoidHom, fun t x => f.property (κ t) x⟩
      left_inv := fun _ => Subtype.ext (AddMonoidHom.ext fun _ => rfl)
      right_inv := fun _ => Subtype.ext (LinearMap.ext fun _ => rfl) }
  let : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  have hcyc := TamePresentation.card_cyclotomicLinearForms_eq_card_eigenvectors_finiteQuotient
    q (κ.comp (ContinuousMonoidHom.ofClass eT))
    (hκ.comp eT.surjective) p hpq ρ χJ
  exact (Nat.card_congr hWild).symm.trans (hCount.trans (congrArg
    (fun m => Nat.card V ^ (@Module.finrank ℚ_[p] K _ _ a.toModule) * m)
    ((Nat.card_congr fEquiv).trans hcyc)))

end JannsenWingberg.Arithmetic
end
