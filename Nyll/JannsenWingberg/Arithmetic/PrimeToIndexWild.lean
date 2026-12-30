/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CyclotomicMarking
public import Nyll.JannsenWingberg.Lifting.PrimeToIndexSylow
public import Nyll.GaloisCohomology.Topology.FiniteInvariantCoefficients

/-! # Prime-to-p index subgroups containing actual wild inertia -/

public section

namespace JannsenWingberg.Arithmetic

open ArithmeticTame CyclotomicMarking SchemeTheory TopRep
open scoped ContRepresentation

variable {p : ℕ} [Fact p.Prime]
variable {D : Type*} [Group D] [TopologicalSpace D] [Finite D] [DiscreteTopology D]

local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/ℚ_[p])

/-- A finite p-adic action has p-group image after restricting to a prime-to-`p` index
open subgroup containing wild inertia and fixing the chosen primitive `p`-th root. -/
theorem exists_open_padicSubgroup_primeToIndex_of_finite_action
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier) [Q.IsMaximal]
    (ρ : Gp →ₜ* D) {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p) :
    ∃ U : OpenSubgroup Gp, padicWildSubgroup p Q ≤ U.toSubgroup ∧ ¬ p ∣ U.toSubgroup.index ∧
      IsPGroup p (U.toSubgroup.map ρ.toMonoidHom) ∧ ∀ g : U, (g : Gp) ζ = ζ := by
  let χ := padicModCyclotomicCharacter hζ
  let ψ := ρ.prod χ
  obtain ⟨U, hU, hIndex, hImg⟩ := exists_openSubgroup_primeToIndex_with_pGroup_image p ψ
    (padicWildSubgroup p Q) (padicWildSubgroup_hasPGroupOpenNormalBasis p Q)
  have hρ : IsPGroup p (U.toSubgroup.map ρ.toMonoidHom) := by
    have h := hImg.map (MonoidHom.fst D (ZMod p)ˣ)
    rw [Subgroup.map_map] at h
    exact h
  have hχ : IsPGroup p (U.toSubgroup.map χ.toMonoidHom) := by
    have h := hImg.map (MonoidHom.snd D (ZMod p)ˣ)
    rw [Subgroup.map_map] at h
    exact h
  refine ⟨U, hU, hIndex, hρ, ?_⟩
  intro g
  let a : U.toSubgroup.map χ.toMonoidHom := ⟨χ g.val, ⟨g.val, g.property, rfl⟩⟩
  obtain ⟨k, hk⟩ := hχ a
  have hPow : χ g.val ^ (p ^ k) = 1 := congrArg Subtype.val hk
  have hCard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have hp : p.Prime := Fact.out
  have hCop : (p ^ k).Coprime (p - 1) :=
    (hp.coprime_pow_of_not_dvd (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.sub_lt hp.pos (by decide : 0 < 1)))).symm
  have ha : χ g.val = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hCop
    (orderOf_dvd_of_pow_eq_one hPow) (hCard ▸ orderOf_dvd_natCard (χ g.val)))
  rw [padicModCyclotomicCharacter_spec hζ, ha, Units.val_one, ZMod.val_one'' hp.ne_one, pow_one]

/-- The same open subgroup can be chosen for an actual finite discrete integral coefficient. -/
theorem exists_open_padicSubgroup_primeToIndex_of_coefficient
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier) [Q.IsMaximal]
    (A : TopRep ℤ Gp) [Finite A] [DiscreteTopology A]
    (hAction : Continuous (fun ga : Gp × A => A.ρ ga.1 ga.2))
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p) :
    ∃ U : OpenSubgroup Gp, padicWildSubgroup p Q ≤ U.toSubgroup ∧ ¬ p ∣ U.toSubgroup.index ∧
      (let _ : Module ℤ A := A.hV2
       IsPGroup p
         (Representation.asGroupHom (A.ρ.toRepresentation.comp U.toSubgroup.subtype)).range) ∧
      ∀ g : U, (g : Gp) ζ = ζ := by
  let : IsTopologicalGroup Gp :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp ℚ_[p] Ωp))
  let : Module ℤ A := A.hV2
  let ρ := A.ρ.toRepresentation.asGroupHom
  let F := ρ.range
  have : Finite (Module.End ℤ A) :=
    Finite.of_injective (fun e : Module.End ℤ A => (e : A → A)) DFunLike.coe_injective
  have : Finite F := inferInstance
  let : TopologicalSpace F := ⊥
  let : DiscreteTopology F := ⟨rfl⟩
  let q := ρ.rangeRestrict
  have hKer : IsOpen (q.ker : Set Gp) := by
    rw [MonoidHom.ker_rangeRestrict]
    exact isOpen_finiteCoefficientActionKernel ℤ Gp A hAction
  let r : Gp →ₜ* F := ⟨q, ProCGroups.MonoidHom.continuous_of_isOpen_ker_to_discrete q hKer⟩
  obtain ⟨U, hWild, hIndex, hImg, hFix⟩ :=
    exists_open_padicSubgroup_primeToIndex_of_finite_action Q r hζ
  refine ⟨U, hWild, hIndex, ?_, hFix⟩
  have hP := hImg.map F.subtype
  have hRange : (U.toSubgroup.map r.toMonoidHom).map F.subtype =
      (Representation.asGroupHom (A.ρ.toRepresentation.comp U.toSubgroup.subtype)).range := by
    ext m
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨r g.val, ⟨g.val, g.property, rfl⟩, rfl⟩
  exact hRange ▸ hP

end JannsenWingberg.Arithmetic
