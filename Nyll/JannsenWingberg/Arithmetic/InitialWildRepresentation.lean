/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.InitialWildEigenCount
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.InducedCoefficientEuler
public import Mathlib.RepresentationTheory.Intertwining
import Nyll.JannsenWingberg.FiniteAlgebra.FiniteRepresentationRecognition
import Nyll.JannsenWingberg.Lifting.FirstWildRepresentation
import Nyll.JannsenWingberg.Lifting.FirstWildIntertwiningMap
import Nyll.JannsenWingberg.FiniteAlgebra.FiniteRegularMultiplicity

/-! # The first arithmetic wild representation -/

public section

open scoped IsMulCommutative MonoidAlgebra
open CategoryTheory ClassFieldTower.ProP SchemeTheory
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

namespace JannsenWingberg.Arithmetic

open ArithmeticTame CyclotomicMarking

variable (p : ℕ) [Fact p.Prime]

local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/ℚ_[p])
local notation "N" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ωp)
local notation "T" => TamePresentation.Carrier p

local instance : IsTopologicalGroup Gp :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp ℚ_[p] Ωp))

local instance : CompactSpace Gp :=
  inferInstanceAs (CompactSpace (InfiniteGalois.profiniteGalGrp ℚ_[p] Ωp))

/-- The image of the original wild subgroup in the first arithmetic quotient
is regular plus cyclotomic for the action by a chosen tame section. -/
theorem exists_padicInitialWildRepresentation
    (Q : Ideal N) [Q.IsMaximal] (e : T ≃ₜ* PadicTameQuotient p Q)
    (s : T →ₜ* Gp)
    (hs : ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp
      (padicTameProjection p Q)).comp s = ContinuousMonoidHom.id T)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p) (J : OpenNormalSubgroup T)
    (hJ : J.toSubgroup ≤ ((padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)).toMonoidHom.ker) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    let χ := (padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)
    let χJ := QuotientGroup.lift (J : Subgroup T) χ.toMonoidHom hJ
    let Δ := T ⧸ (J : Subgroup T)
    let Γ := (markedPreimage π J : Subgroup Gp)
    let line : Representation (ZMod p) Δ (ZMod p) :=
      ClassFieldTheory.Brauer.scalarCharacterRepresentation ((Units.coeHom (ZMod p)).comp χJ)
    ∃ F : OpenNormalSubgroup Gp,
      (F : Subgroup Gp) = (closedPowerCommutator p Γ).map Γ.subtype ∧
      let q := (quotientProj F).toMonoidHom.domRestrict π.toMonoidHom.ker
      let W := q.range
      let r := q.rangeRestrict
      ∃ hc : IsMulCommutative W,
        letI : IsMulCommutative W := hc
        ∃ hp : ∀ x : W, x ^ p = 1,
          letI : Module (ZMod p) (Additive W) := AddCommGroup.zmodModule (fun x => hp x.toMul)
          ∃ ρ : Representation (ZMod p) Δ (Additive W),
            (∀ t x, (ρ (quotientProj J t)).toFun (Additive.ofMul (r x)) =
              Additive.ofMul (r (MulAut.conjNormal (s t) x))) ∧
            Nonempty (ρ.Equiv ((Representation.leftRegular (ZMod p) Δ).prod line)) := by
  intro π χ χJ Δ Γ line
  have hLayer := exists_padicInitialWildHom_count_eq_card_eigenvectors p Q e s hs hζ J hJ
  obtain ⟨F, hF, hCount⟩ := hLayer
  refine ⟨F, hF, ?_⟩
  intro q W r
  let J₀ : Subgroup T := J
  let Γ₀ := J₀.comap π.toMonoidHom
  have hF₀ : (F : Subgroup Gp) = (closedPowerCommutator p Γ₀).map Γ₀.subtype := hF
  have hDescent := exists_firstWildRepresentation p π s hs J₀ F hF₀
  obtain ⟨hc, hp, ρ, hρ⟩ := hDescent
  let : IsMulCommutative W := hc
  let : Module (ZMod p) (Additive W) := AddCommGroup.zmodModule (fun x => hp x.toMul)
  refine ⟨hc, hp, ρ, hρ, ?_⟩
  let : Finite (Additive W) := inferInstanceAs (Finite ↥q.range)
  let : Finite ((ZMod p)[Δ]) := Finite.of_injective
    (fun f : (ZMod p)[Δ] => (f.coeff : Δ → ZMod p))
    (fun _ _ h => MonoidAlgebra.coeff_injective (Finsupp.ext (congrFun h)))
  apply Representation.nonempty_equiv_of_card_intertwiningMap
  intro V _ _ _ σ
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup (ZMod p)
  let κ := (quotientProj J).toMonoidHom
  have hκ : Function.Surjective κ := QuotientGroup.mk'_surjective _
  let eRep := firstWildIntertwiningMapEquiv p κ hκ r q.rangeRestrict_surjective
    (fun t x => MulAut.conjNormal (s t) x) ρ σ hρ
  have hRegular := Representation.card_intertwiningMap_regular_prod_scalar σ line
    (fun δ => (χJ δ : ZMod p)) (fun _ _ => rfl)
  exact (Nat.card_congr eRep).symm.trans ((hCount V σ).trans hRegular.symm)

open LocalFieldTheory

universe u

/-- The actual first wild image of the original absolute Galois group carries
the regular representation with its original p-adic degree as multiplicity,
together with the original cyclotomic line, under the given tame section. -/
theorem exists_padicFiniteExtensionInitialWildRepresentation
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
    let Δ := T₀ ⧸ (J : Subgroup T₀)
    let Γ := (markedPreimage π J : Subgroup Gal(SeparableClosure K/K))
    let d := @Module.finrank ℚ_[p] K _ _ a.toModule
    let line : Representation (ZMod p) Δ (ZMod p) :=
      ClassFieldTheory.Brauer.scalarCharacterRepresentation ((Units.coeHom (ZMod p)).comp χJ)
    ∃ F : OpenNormalSubgroup Gal(SeparableClosure K/K),
      (F : Subgroup Gal(SeparableClosure K/K)) =
        (closedPowerCommutator p Γ).map Γ.subtype ∧
      let qF := (quotientProj F).toMonoidHom.domRestrict π.toMonoidHom.ker
      let W := qF.range
      let r := qF.rangeRestrict
      ∃ hc : IsMulCommutative W,
        let : IsMulCommutative W := hc
        ∃ hp : ∀ x : W, x ^ p = 1,
          let : Module (ZMod p) (Additive W) := AddCommGroup.zmodModule (fun x => hp x.toMul)
          ∃ ρ : Representation (ZMod p) Δ (Additive W),
            (∀ t x, (ρ (quotientProj J t)).toFun (Additive.ofMul (r x)) =
              Additive.ofMul (r (MulAut.conjNormal (s t) x))) ∧
            Nonempty (ρ.Equiv ((Representation.free (ZMod p) Δ (Fin d)).prod line)) := by
  intro χJ Δ Γ d line
  let : IsTopologicalGroup Gal(SeparableClosure K/K) :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let : CompactSpace Gal(SeparableClosure K/K) :=
    inferInstanceAs (CompactSpace (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let : IsTopologicalGroup T₀ :=
    Topology.IsInducing.isTopologicalGroup eT.symm eT.symm.toHomeomorph.isInducing
  let : CompactSpace T₀ := eT.toHomeomorph.compactSpace
  obtain ⟨F, hF, hCount⟩ :=
    exists_padicFiniteExtensionInitialWildHom_count_eq_card_eigenvectors p K q hpq eT
      π s hs hζ χ hχ J hJ
  refine ⟨F, hF, ?_⟩
  intro qF W r
  let J₀ : Subgroup T₀ := J
  let Γ₀ := J₀.comap π.toMonoidHom
  have hF₀ : (F : Subgroup Gal(SeparableClosure K/K)) =
      (closedPowerCommutator p Γ₀).map Γ₀.subtype := hF
  obtain ⟨hc, hp, ρ, hρ⟩ := exists_firstWildRepresentation p π s hs J₀ F hF₀
  let : IsMulCommutative W := hc
  let : Module (ZMod p) (Additive W) := AddCommGroup.zmodModule (fun x => hp x.toMul)
  refine ⟨hc, hp, ρ, hρ, ?_⟩
  let : Finite (Additive W) := inferInstanceAs (Finite ↥qF.range)
  let : Finite ((ZMod p)[Δ]) := Finite.of_injective
    (fun f : (ZMod p)[Δ] => (f.coeff : Δ → ZMod p))
    (fun _ _ h => MonoidAlgebra.coeff_injective (Finsupp.ext (congrFun h)))
  let : Finite (Fin d →₀ (ZMod p)[Δ]) :=
    Finite.of_injective (fun f : Fin d →₀ (ZMod p)[Δ] => (f : Fin d → (ZMod p)[Δ]))
      DFunLike.coe_injective
  apply Representation.nonempty_equiv_of_card_intertwiningMap
  intro V _ _ _ σ
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup (ZMod p)
  let κ := (quotientProj J).toMonoidHom
  have hκ : Function.Surjective κ := QuotientGroup.mk'_surjective _
  let eRep := firstWildIntertwiningMapEquiv p κ hκ r qF.rangeRestrict_surjective
    (fun t x => MulAut.conjNormal (s t) x) ρ σ hρ
  have hRegular := Representation.card_intertwiningMap_free_prod_scalar d σ line
    (fun δ => (χJ δ : ZMod p)) (fun _ _ => rfl)
  exact (Nat.card_congr eRep).symm.trans ((hCount V σ).trans hRegular.symm)

end JannsenWingberg.Arithmetic
