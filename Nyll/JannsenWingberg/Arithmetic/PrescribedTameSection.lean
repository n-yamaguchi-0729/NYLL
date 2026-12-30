/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CyclotomicSection
import Nyll.JannsenWingberg.Tame.TameSection

/-!
# The actual tame section with prescribed finite cyclotomic action

The marked tame equivalence transports the splitting theorem to the closed
cyclotomic graph subgroup. Inclusion then gives the section into the actual
p-adic absolute Galois group.
-/

public section

noncomputable section

namespace JannsenWingberg.CyclotomicMarking

open ArithmeticTame SchemeTheory ProCGroups

variable {p : ℕ} [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)
local notation "reduce" => ZMod.unitsMap (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0))

variable (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier) [Q.IsMaximal]

/-- Any continuous lift of the mod-`p` cyclotomic marking is the actual action on `p²`-th roots
along a continuous section of the original tame projection. -/
theorem exists_padicTameSection_with_cyclotomic_action {ζ : Ωp}
    (hζ : IsPrimitiveRoot ζ (p ^ 2)) (β : PadicTameQuotient p Q →ₜ* (ZMod (p ^ 2))ˣ)
    (hβ : ∀ t, reduce (β t) =
      padicTameModCyclotomicCharacter Q (primitiveRoot_of_primeSquare hζ) t) :
    ∃ s : PadicTameQuotient p Q →ₜ* Gp,
      (padicTameProjection p Q).comp s = ContinuousMonoidHom.id (PadicTameQuotient p Q) ∧
        (padicPrimeSquareCyclotomicCharacter hζ).comp s = β := by
  let E := cyclotomicSectionSubgroup Q hζ β
  let f := cyclotomicSectionProjection Q hζ β
  let e := markedTameEquiv p Q
  let eInv : PadicTameQuotient p Q →ₜ* TamePresentation.Carrier p :=
    ContinuousMonoidHom.ofClass e.symm
  let π := eInv.comp f
  have hf : Function.Surjective f := cyclotomicSectionProjection_surjective Q hζ β hβ
  have hπ : Function.Surjective π := e.symm.surjective.comp hf
  have hker : π.toMonoidHom.ker = f.toMonoidHom.ker :=
    MonoidHom.ker_comp_of_injective f.toMonoidHom e.symm.toMulEquiv.toMonoidHom e.symm.injective
  have hP : ProC.HasPGroupOpenNormalBasis p π.toMonoidHom.ker := by
    rw [hker]
    exact cyclotomicSectionProjection_kernel_hasPGroupOpenNormalBasis Q hζ β
  have : T2Space Gp := krullTopology_t2
  have : CompactSpace E := isCompact_iff_compactSpace.mp
    (cyclotomicSectionSubgroup_isClosed Q hζ β).isCompact
  obtain ⟨s, hs⟩ := TamePresentation.exists_section_of_proP_kernel p π hπ hP
  let sE := s.comp eInv
  let sG := (ProCGroups.ContinuousMonoidHom.subtype E).comp sE
  have hπ_apply (t : PadicTameQuotient p Q) : padicTameProjection p Q (sG t) = t := by
    change padicTameProjection p Q (sE t).val = t
    rw [← cyclotomicSectionProjection_apply Q hζ β]
    exact e.symm.injective (DFunLike.congr_fun hs (e.symm t))
  refine ⟨sG, ContinuousMonoidHom.ext hπ_apply, ?_⟩
  apply ContinuousMonoidHom.ext
  intro t
  have ht := (mem_cyclotomicSectionSubgroup Q hζ β (sE t).val).mp (sE t).property
  change padicPrimeSquareCyclotomicCharacter hζ (sG t) = β (padicTameProjection p Q (sG t)) at ht
  rw [hπ_apply] at ht
  exact ht

end JannsenWingberg.CyclotomicMarking
