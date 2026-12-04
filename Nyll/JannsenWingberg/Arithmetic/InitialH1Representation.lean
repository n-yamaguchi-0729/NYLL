/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.InitialWildRepresentation
public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionTameComparison
public import Nyll.JannsenWingberg.Lifting.SectionH1Action
public import Nyll.ProCGroups.Profinite.OpenSubgroups
import Nyll.JannsenWingberg.Arithmetic.AbsoluteWildImageProP
import Nyll.JannsenWingberg.Arithmetic.FiniteCyclotomicContinuity
import Nyll.JannsenWingberg.Arithmetic.PadicIntegerRingBase
import Nyll.JannsenWingberg.FiniteAlgebra.RepresentationDual
import Nyll.JannsenWingberg.FiniteAlgebra.FreeRepresentationDual
import Nyll.JannsenWingberg.Lifting.SectionH1Split
import Nyll.JannsenWingberg.Tame.TameUnramifiedLine
import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPrimeExclusion
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The first arithmetic degree-one representation and its unramified summand -/

public section

open scoped IsMulCommutative
open CategoryTheory ClassFieldTower.ProP SchemeTheory
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

namespace JannsenWingberg.Arithmetic

open ArithmeticTame CyclotomicMarking

variable (p : ℕ) [Fact p.Prime]

attribute [local instance] continuousH1ZModModule

local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/ℚ_[p])
local notation "N" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ωp)
local notation "T" => TamePresentation.Carrier p
local notation "k" => ZMod p

local instance : IsTopologicalGroup Gp :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp ℚ_[p] Ωp))

/-- Degree-one classes of an actual arithmetic tame preimage form the sum of the
unramified line, the inverse cyclotomic line, and the regular representation.
The first factor consists exactly of characters vanishing on arithmetic inertia. -/
theorem exists_padicInitialH1Representation
    (Q : Ideal N) [Q.IsMaximal] (e : T ≃ₜ* PadicTameQuotient p Q)
    (hDegree : (padicTameDegree p Q).comp (ContinuousMonoidHom.toContinuousMonoidHom e) =
      TamePresentation.degree p)
    (s : T →ₜ* Gp)
    (hs : ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp
      (padicTameProjection p Q)).comp s = ContinuousMonoidHom.id T)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p) (J : OpenNormalSubgroup T)
    (hJ : J.toSubgroup ≤ ((padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)).toMonoidHom.ker) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    let χ := (padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)
    let J₀ : Subgroup T := J
    let χJ := QuotientGroup.lift J₀ χ.toMonoidHom hJ
    let Δ := T ⧸ J₀
    let Γ := J₀.comap π.toMonoidHom
    let H := ContinuousH1ZMod (p := p) (G := Γ)
    let lineInv : Representation (ZMod p) Δ (ZMod p) :=
      ClassFieldTheory.Brauer.scalarCharacterRepresentation ((Units.coeHom k).comp χJ⁻¹)
    let ρH := sectionConjugationH1 p π s hs J₀
    let target := (Representation.trivial k Δ k).prod
      ((Representation.leftRegular k Δ).prod lineInv)
    ∃ eH : ρH.Equiv target, ∀ c : H,
      (eH c).2 = 0 ↔ ∀ g : Γ, padicTameDegree p Q (padicTameProjection p Q (g : Gp)) = 1 →
        c (Additive.ofMul g) = 0 := by
  intro π χ J₀ χJ Δ Γ H lineInv ρH target
  have hWild := exists_padicInitialWildRepresentation p Q e s hs hζ J hJ
  obtain ⟨F, hF, hWild⟩ := hWild
  let P := π.toMonoidHom.ker
  let q := (quotientProj F).toMonoidHom.domRestrict P
  let W := q.range
  let r := q.rangeRestrict
  obtain ⟨hc, hp, ρ, hρ, ⟨ew⟩⟩ := hWild
  let : IsMulCommutative W := hc
  let : Module k (Additive W) := AddCommGroup.zmodModule (fun x => hp x.toMul)
  have hr : Function.Surjective r := q.rangeRestrict_surjective
  have hF₀ : (F : Subgroup Gp) = (closedPowerCommutator p Γ).map Γ.subtype := hF
  let : DiscreteTopology (Gp ⧸ (F : Subgroup Gp)) := QuotientGroup.discreteTopology F.isOpen
  let r₀ : P →ₜ* W :=
    ⟨r, ((quotientProj F).continuous_toFun.comp continuous_subtype_val).subtype_mk _⟩
  have hKer (x : P) (hx : r₀ x = 1) : (x : Gp) ∈ (F : Subgroup Gp) :=
    quotientProj_eq_one_iff.mp (congrArg Subtype.val hx)
  have hUnram := TamePresentation.exists_unramifiedH1Equiv p p dvd_rfl J
  obtain ⟨_, eJ, _, hJinv, hJdeg⟩ := hUnram
  let I := (TamePresentation.degree p).toMonoidHom.ker
  have hJinertia (j : J₀) (hj : j.1 ∈ I) (c : ContinuousH1ZMod (p := p) (G := J₀)) :
      c (Additive.ofMul j) = 0 := hJdeg j (MonoidHom.mem_ker.mp hj) c
  have hSplit := exists_sectionH1Equiv_trivial_prod_dual p π s hs J₀ (F : Subgroup Gp) I
    hF₀ r₀ hr hKer ρ hρ eJ hJinv hJinertia
  obtain ⟨er, hInertia⟩ := hSplit
  let line : Representation (ZMod p) Δ (ZMod p) :=
    ClassFieldTheory.Brauer.scalarCharacterRepresentation ((Units.coeHom k).comp χJ)
  have eχ := Representation.dualScalarEquiv line lineInv (fun δ => (χJ δ : k))
    (fun _ _ => rfl) (fun δ x => by
      change (↑((χJ δ)⁻¹) : k) * x = (χJ δ⁻¹ : k) * x
      rw [map_inv])
  let eWD := ew.dual.symm.trans
    ((Representation.dualProdEquiv (Representation.leftRegular k Δ) line).symm.trans
      ((Representation.leftRegularEquivDual k Δ).symm.prodCongr eχ))
  let eH := er.trans ((Representation.Equiv.refl (Representation.trivial k Δ k)).prodCongr eWD)
  refine ⟨eH, fun c => ?_⟩
  have hCoord : (eH c).2 = eWD (er c).2 := rfl
  have hMapZero : eWD (er c).2 = 0 ↔ (er c).2 = 0 := eWD.toLinearEquiv.map_eq_zero_iff
  have hZero : (eH c).2 = 0 ↔ (er c).2 = 0 := by
    exact ⟨fun h => hMapZero.mp (hCoord.symm.trans h), fun h => hCoord.trans (hMapZero.mpr h)⟩
  have hdeg (g : Gp) : padicTameDegree p Q (padicTameProjection p Q g) =
      TamePresentation.degree p (π g) := by
    have h := DFunLike.congr_fun hDegree (π g)
    change padicTameDegree p Q (e (e.symm (padicTameProjection p Q g))) = _ at h
    rw [e.apply_symm_apply] at h
    exact h
  refine hZero.trans ((hInertia c).trans ?_)
  constructor
  · intro hc g hg
    exact hc g (MonoidHom.mem_ker.mpr ((hdeg g.1).symm.trans hg))
  · intro hc g hg
    exact hc g ((hdeg g.1).trans (MonoidHom.mem_ker.mp hg))

open LocalFieldTheory

universe u

/-- The original open absolute subgroup of an arbitrary finite p-adic extension
has its unramified line, inverse cyclotomic line, and one regular summand for
each original p-adic degree. The same section acts throughout, and the first
coordinate is characterized by the kernel of the caller's actual degree map. -/
theorem exists_padicFiniteExtensionInitialH1Representation
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [a : Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (q : ℕ) (hpq : p ∣ q) {T₀ : Type u} [Group T₀] [TopologicalSpace T₀]
    (eT : TamePresentation.Carrier q ≃ₜ* T₀)
    (dT : T₀ →ₜ* ClassFormation.ZHatMul)
    (hDegree : dT.comp (ContinuousMonoidHom.toContinuousMonoidHom eT) =
      TamePresentation.degree q)
    (π : Gal(SeparableClosure K/K) →ₜ* T₀) (s : T₀ →ₜ* Gal(SeparableClosure K/K))
    (hs : π.comp s = ContinuousMonoidHom.id T₀)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ p) (χ : T₀ →ₜ* (ZMod p)ˣ)
    (hχ : ∀ g : Gal(SeparableClosure K/K), χ (π g) = hζ.autToPow K g)
    (J : OpenNormalSubgroup T₀) (hJ : J.toSubgroup ≤ χ.toMonoidHom.ker) :
    let J₀ : Subgroup T₀ := J
    let χJ := QuotientGroup.lift J₀ χ.toMonoidHom hJ
    let Δ := T₀ ⧸ J₀
    let Γ := J₀.comap π.toMonoidHom
    let H := ContinuousH1ZMod (p := p) (G := Γ)
    let n := @Module.finrank ℚ_[p] K _ _ a.toModule
    let lineInv : Representation (ZMod p) Δ (ZMod p) :=
      ClassFieldTheory.Brauer.scalarCharacterRepresentation ((Units.coeHom (ZMod p)).comp χJ⁻¹)
    let ρH := sectionConjugationH1 p π s hs J₀
    let target := (Representation.trivial (ZMod p) Δ (ZMod p)).prod
      ((Representation.free (ZMod p) Δ (Fin n)).prod lineInv)
    ∃ eH : ρH.Equiv target, ∀ c : H,
      (eH c).2 = 0 ↔ ∀ g : Γ, dT (π (g : Gal(SeparableClosure K/K))) = 1 →
        c (Additive.ofMul g) = 0 := by
  intro J₀ χJ Δ Γ H n lineInv ρH target
  let : IsTopologicalGroup Gal(SeparableClosure K/K) :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let : IsTopologicalGroup T₀ :=
    Topology.IsInducing.isTopologicalGroup eT.symm eT.symm.toHomeomorph.isInducing
  let : CompactSpace T₀ := eT.toHomeomorph.compactSpace
  obtain ⟨F, hF, hWild⟩ := exists_padicFiniteExtensionInitialWildRepresentation
    p K q hpq eT π s hs hζ χ hχ J hJ
  let P := π.toMonoidHom.ker
  let qF := (quotientProj F).toMonoidHom.domRestrict P
  let W := qF.range
  let r := qF.rangeRestrict
  obtain ⟨hc, hp, ρ, hρ, ⟨ew⟩⟩ := hWild
  let : IsMulCommutative W := hc
  let : Module (ZMod p) (Additive W) := AddCommGroup.zmodModule (fun x => hp x.toMul)
  have hr : Function.Surjective r := qF.rangeRestrict_surjective
  have hF₀ : (F : Subgroup Gal(SeparableClosure K/K)) =
      (closedPowerCommutator p Γ).map Γ.subtype := hF
  let : DiscreteTopology (Gal(SeparableClosure K/K) ⧸ (F : Subgroup Gal(SeparableClosure K/K))) :=
    QuotientGroup.discreteTopology F.isOpen
  let r₀ : P →ₜ* W :=
    ⟨r, ((quotientProj F).continuous_toFun.comp continuous_subtype_val).subtype_mk _⟩
  have hKer (x : P) (hx : r₀ x = 1) : (x : Gal(SeparableClosure K/K)) ∈
      (F : Subgroup Gal(SeparableClosure K/K)) :=
    quotientProj_eq_one_iff.mp (congrArg Subtype.val hx)
  let J' : OpenNormalSubgroup (TamePresentation.Carrier q) :=
    ProCGroups.OpenNormalSubgroup.comap eT.toMonoidHom eT.continuous_toFun J
  have hBack (j : J₀) : eT.symm j.val ∈ (J' : Subgroup (TamePresentation.Carrier q)) := by
    change eT (eT.symm j.val) ∈ J₀
    rw [eT.apply_symm_apply]
    exact j.property
  let eJ : (J' : Subgroup (TamePresentation.Carrier q)) ≃ₜ* J₀ :=
    { toFun := fun j => ⟨eT j.val, j.property⟩
      invFun := fun j => ⟨eT.symm j.val, hBack j⟩
      left_inv := fun j => Subtype.ext (eT.symm_apply_apply j.val)
      right_inv := fun j => Subtype.ext (eT.apply_symm_apply j.val)
      map_mul' := fun j l => Subtype.ext (map_mul eT j.val l.val)
      continuous_toFun := (eT.continuous_toFun.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eT.continuous_invFun.comp continuous_subtype_val).subtype_mk hBack }
  let rJ : ContinuousH1ZMod (p := p) (G := J₀) →ₗ[ZMod p]
      ContinuousH1ZMod (p := p) (G := (J' : Subgroup (TamePresentation.Carrier q))) :=
    ({ toFun := fun c => c.comp
         ⟨eJ.toMulEquiv.toMonoidHom.toAdditive, eJ.continuous_toFun⟩
       map_zero' := rfl
       map_add' := fun _ _ => rfl } :
      ContinuousH1ZMod (p := p) (G := J₀) →+
        ContinuousH1ZMod (p := p)
          (G := (J' : Subgroup (TamePresentation.Carrier q)))).toZModLinearMap p
  let lJ : ContinuousH1ZMod (p := p) (G := (J' : Subgroup (TamePresentation.Carrier q))) →ₗ[ZMod p]
      ContinuousH1ZMod (p := p) (G := J₀) :=
    ({ toFun := fun c => c.comp
         ⟨eJ.symm.toMulEquiv.toMonoidHom.toAdditive, eJ.continuous_invFun⟩
       map_zero' := rfl
       map_add' := fun _ _ => rfl } :
      ContinuousH1ZMod (p := p) (G := (J' : Subgroup (TamePresentation.Carrier q))) →+
        ContinuousH1ZMod (p := p) (G := J₀)).toZModLinearMap p
  let eJH : ContinuousH1ZMod (p := p) (G := J₀) ≃ₗ[ZMod p]
      ContinuousH1ZMod (p := p) (G := (J' : Subgroup (TamePresentation.Carrier q))) :=
    LinearEquiv.ofLinearMap rJ lJ
      (by
        ext c x
        change c (Additive.ofMul (eJ.symm (eJ x.toMul))) = c x
        exact congrArg (fun j => c (Additive.ofMul j)) (eJ.symm_apply_apply x.toMul))
      (by
        ext c x
        change c (Additive.ofMul (eJ (eJ.symm x.toMul))) = c x
        exact congrArg (fun j => c (Additive.ofMul j)) (eJ.apply_symm_apply x.toMul))
  obtain ⟨_, eJ', _, hJinv', hJdeg'⟩ :=
    TamePresentation.exists_unramifiedH1Equiv p q hpq J'
  have hJinv (t : T₀) (j : J₀) (c : ContinuousH1ZMod (p := p) (G := J₀)) :
      c (Additive.ofMul (MulAut.conjNormal t j)) = c (Additive.ofMul j) := by
    have h := hJinv' (eT.symm t) (eJ.symm j) (rJ c)
    change c (Additive.ofMul (eJ (MulAut.conjNormal (eT.symm t) (eJ.symm j)))) =
      c (Additive.ofMul (eJ (eJ.symm j))) at h
    have he : eJ (MulAut.conjNormal (eT.symm t) (eJ.symm j)) = MulAut.conjNormal t j := by
      apply Subtype.ext
      change eT (eT.symm t * eT.symm j.val * (eT.symm t)⁻¹) = t * j.val * t⁻¹
      rw [map_mul, map_mul, map_inv, eT.apply_symm_apply, eT.apply_symm_apply]
    rwa [he, eJ.apply_symm_apply] at h
  let I := dT.toMonoidHom.ker
  have hJinertia (j : J₀) (hj : j.val ∈ I)
      (c : ContinuousH1ZMod (p := p) (G := J₀)) : c (Additive.ofMul j) = 0 := by
    have hDegreeJ := DFunLike.congr_fun hDegree (eT.symm j.val)
    change dT (eT (eT.symm j.val)) = TamePresentation.degree q (eT.symm j.val) at hDegreeJ
    rw [eT.apply_symm_apply] at hDegreeJ
    have hj' : TamePresentation.degree q ((eJ.symm j).val) = 1 :=
      hDegreeJ.symm.trans (MonoidHom.mem_ker.mp hj)
    have h := hJdeg' (eJ.symm j) hj' (rJ c)
    change c (Additive.ofMul (eJ (eJ.symm j))) = 0 at h
    rwa [eJ.apply_symm_apply] at h
  obtain ⟨er, hInertia⟩ := exists_sectionH1Equiv_trivial_prod_dual p π s hs J₀
    (F : Subgroup Gal(SeparableClosure K/K)) I hF₀ r₀ hr hKer ρ hρ
    (eJH.trans eJ') hJinv hJinertia
  let line : Representation (ZMod p) Δ (ZMod p) :=
    ClassFieldTheory.Brauer.scalarCharacterRepresentation ((Units.coeHom (ZMod p)).comp χJ)
  have eχ := Representation.dualScalarEquiv line lineInv (fun δ => (χJ δ : ZMod p))
    (fun _ _ => rfl) (fun δ x => by
      change (↑((χJ δ)⁻¹) : ZMod p) * x = (χJ δ⁻¹ : ZMod p) * x
      rw [map_inv])
  let eWD := ew.dual.symm.trans
    ((Representation.dualProdEquiv (Representation.free (ZMod p) Δ (Fin n)) line).symm.trans
      ((Representation.freeEquivDual (ZMod p) Δ (Fin n)).symm.prodCongr eχ))
  let eH := er.trans
    ((Representation.Equiv.refl (Representation.trivial (ZMod p) Δ (ZMod p))).prodCongr eWD)
  refine ⟨eH, fun c => ?_⟩
  have hCoord : (eH c).2 = eWD (er c).2 := rfl
  have hMapZero : eWD (er c).2 = 0 ↔ (er c).2 = 0 := eWD.toLinearEquiv.map_eq_zero_iff
  have hZero : (eH c).2 = 0 ↔ (er c).2 = 0 :=
    ⟨fun h => hMapZero.mp (hCoord.symm.trans h), fun h => hCoord.trans (hMapZero.mpr h)⟩
  exact hZero.trans (hInertia c)

open scoped ValuativeRel

/-- The literal tame quotient of the original finite p-adic extension carries
the character of the supplied primitive root. Its actual wild pro-p subgroup
constructs this character, and the same marked equivalence and section give the
first H1 representation at every level in its kernel. -/
theorem exists_actualPadicFiniteExtensionInitialH1Representation
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [a : Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (Q : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier) [Q.IsMaximal]
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ p) :
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      localNormalization_isLocalRing K (SeparableClosure K)
    let _ : Fintype 𝓀[K] := Fintype.ofFinite _
    let f := Module.finrank 𝓀[ℚ_[p]] 𝓀[K]
    let T₀ := LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) Q
    let π := LocalTame.projection 𝒪[K] K (SeparableClosure K) Q
    ∀ (eT : TamePresentation.Carrier (p ^ f) ≃ₜ* T₀)
      (_hDegree : (LocalTame.degree 𝒪[K] K (SeparableClosure K) Q).comp
        (ContinuousMonoidHom.toContinuousMonoidHom eT) = TamePresentation.degree (p ^ f))
      (s : T₀ →ₜ* Gal(SeparableClosure K/K))
      (hs : π.comp s = ContinuousMonoidHom.id T₀),
      ∃ χ : T₀ →ₜ* (ZMod p)ˣ,
        (∀ g : Gal(SeparableClosure K/K), χ (π g) = hζ.autToPow K g) ∧
        ∀ (J : OpenNormalSubgroup T₀) (hJ : J.toSubgroup ≤ χ.toMonoidHom.ker),
          let J₀ : Subgroup T₀ := J
          let χJ := QuotientGroup.lift J₀ χ.toMonoidHom hJ
          let Δ := T₀ ⧸ J₀
          let Γ := J₀.comap π.toMonoidHom
          let H := ContinuousH1ZMod (p := p) (G := Γ)
          let n := @Module.finrank ℚ_[p] K _ _ a.toModule
          let lineInv : Representation (ZMod p) Δ (ZMod p) :=
            ClassFieldTheory.Brauer.scalarCharacterRepresentation
              ((Units.coeHom (ZMod p)).comp χJ⁻¹)
          let ρH := sectionConjugationH1 p π s hs J₀
          let target := (Representation.trivial (ZMod p) Δ (ZMod p)).prod
            ((Representation.free (ZMod p) Δ (Fin n)).prod lineInv)
          ∃ eH : ρH.Equiv target, ∀ c : H,
            (eH c).2 = 0 ↔ ∀ g : Γ,
              LocalTame.degree 𝒪[K] K (SeparableClosure K) Q
                (π (g : Gal(SeparableClosure K/K))) = 1 → c (Additive.ofMul g) = 0 := by
  intro instLocal instFinite f T₀ π eT hDegree s hs
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  let : ∀ i : ℕ, HasEnoughRootsOfUnity (SeparableClosure K) (p ^ i) := fun _ => inferInstance
  let : CharP (IsLocalRing.ResidueField 𝒪[K]) p := padicIntegerRing_residueCharP p K
  let P := LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) Q
  have hP : ProCGroups.ProC.HasPGroupOpenNormalBasis p P :=
    normalizationWildImage_hasPGroupOpenNormalBasis 𝒪[K] K (SeparableClosure K) Q p
  let χ₀ : Gal(SeparableClosure K/K) →ₜ* (ZMod p)ˣ :=
    { toMonoidHom := hζ.autToPow K
      continuous_toFun := by
        let continuousAt (m : ℕ) : Prop :=
          ∀ hm : m ≠ 0,
            let _ : NeZero m := ⟨hm⟩
            ∀ h : IsPrimitiveRoot ζ m, Continuous (h.autToPow K)
        have hPower : continuousAt (p ^ 1) := by
          intro hm inst h
          exact (primePowerRootCharacter K (SeparableClosure K) p 1 h).continuous_toFun
        have hPrime : continuousAt p :=
          Eq.mp (congrArg continuousAt (pow_one p)) hPower
        exact hPrime hp.ne_zero hζ }
  have hCardUnits : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hCoprime : p.Coprime (p - 1) :=
    (Nat.coprime_self_sub_right (Nat.one_le_of_lt hp.pos)).mpr (Nat.coprime_one_right p)
  have hUnits : ProCGroups.FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ) (ZMod p)ˣ := by
    refine ⟨inferInstance, ?_⟩
    intro ℓ _ hOutside hDiv
    have hℓ : ℓ = p := by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using hOutside
    subst ℓ
    rw [hCardUnits] at hDiv
    exact hp.coprime_iff_not_dvd.mp hCoprime hDiv
  have hPker : P ≤ χ₀.toMonoidHom.ker := by
    intro g hg
    change χ₀ g = 1
    exact ProCGroups.ProC.continuousMonoidHom_eq_one_of_proP_to_finite_sigmaGroup
      (sigma := ({p}ᶜ : Set ℕ)) p (fun hc => hc (Set.mem_singleton p)) hP hUnits
      (χ₀.comp (ProCGroups.ContinuousMonoidHom.subtype P)) ⟨g, hg⟩
  let χ : T₀ →ₜ* (ZMod p)ˣ := ProCGroups.QuotientGroup.liftₜ P χ₀ hPker
  have hχ (g : Gal(SeparableClosure K/K)) : χ (π g) = hζ.autToPow K g :=
    ProCGroups.QuotientGroup.liftₜ_apply_mk P χ₀ hPker g
  refine ⟨χ, hχ, ?_⟩
  intro J hJ
  have hf : 0 < f := (padicFiniteExtension_degree_formula p K).2.1
  exact exists_padicFiniteExtensionInitialH1Representation p K (p ^ f)
    (dvd_pow_self p hf.ne') eT (LocalTame.degree 𝒪[K] K (SeparableClosure K) Q)
    hDegree π s hs hζ χ hχ J hJ

end JannsenWingberg.Arithmetic
