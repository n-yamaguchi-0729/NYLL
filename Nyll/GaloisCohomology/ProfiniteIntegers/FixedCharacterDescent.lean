/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.FixedCharacters
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualMonotonicity
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-! # Invariant ℓ-adic characters and residual quotients -/

public section

universe u v

open Function ProCGroups ProCGroups.ProC

namespace ProCGroups.Abelian

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (σ : Set ℕ) (ℓ : ℕ) [Fact ℓ.Prime]

local notation "A" => TopologicalAbelianization G
local notation "R" => proCResidualCore (FiniteGroupClass.sigmaGroup σ) A

omit [TotallyDisconnectedSpace G] [T2Space G] in
/-- An integral ℓ-adic character kills the pro-Σ residual core
whenever Σ contains ℓ. -/
theorem sigmaResidualCore_le_ker_padicCharacter (hℓ : ℓ ∈ σ)
    (χ : G →ₜ* Multiplicative (PadicInt ℓ)) :
    proCResidualCore (FiniteGroupClass.sigmaGroup σ) G ≤ χ.toMonoidHom.ker := by
  have hc : ∀ {Q : Type u} [Group Q], FiniteGroupClass.pGroup ℓ Q →
      FiniteGroupClass.sigmaGroup σ Q := by
    intro Q _ hQ
    have : Finite Q := hQ.1
    obtain ⟨n, hn⟩ := hQ.2.exists_card_eq
    refine ⟨hQ.1, ?_⟩
    rw [hn]
    exact FiniteGroupClass.IsSigmaNumber.prime_pow_of_mem hℓ Fact.out
  exact (proCResidualCore_antitone hc).trans (proPResidualCore_le_ker_padicCharacter χ)

variable (K : Type v) [Field K] [HasEnoughRootsOfUnity K ℓ]
    [TopologicalSpace (rootsOfUnity ℓ K)] [DiscreteTopology (rootsOfUnity ℓ K)]
    [Finite (G →ₜ* rootsOfUnity ℓ K)]

include K in
/-- If the induced action on the pro-Σ geometric abelianization
has no nontrivial fixed point, each invariant ℓ-adic character
vanishes for ℓ in Σ with finite character group modulo ℓ. -/
theorem padicCharacter_eq_one_of_sigma_fixed_eq_one (hℓ : ℓ ∈ σ)
    (F : G ≃ₜ* G)
    (hf : ∀ a : A ⧸ R,
      residualQuotientContinuousMulEquiv (FiniteGroupClass.sigmaGroup_fullFormation σ).hereditary
        (TopologicalAbelianization.congr F) a = a → a = 1)
    (χ : G →ₜ* Multiplicative (PadicInt ℓ)) (hχ : ∀ a, χ (F a) = χ a) (x : G) :
    χ x = 1 := by
  have : TotallyDisconnectedSpace A := ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  have : IsClosed (R : Set A) := proCResidualCore_isClosed _ _
  have : TotallyDisconnectedSpace (A ⧸ R) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal R (proCResidualCore_isClosed _ _)
  let q : G →ₜ* A ⧸ R := (show A →ₜ* A ⧸ R from
    ⟨QuotientGroup.mk' R, QuotientGroup.continuous_mk⟩).comp (TopologicalAbelianization.mkₜ G)
  have hq : Surjective q :=
    (QuotientGroup.mk'_surjective R).comp (TopologicalAbelianization.surjective_mk G)
  have : Finite (A ⧸ R →ₜ* rootsOfUnity ℓ K) := by
    refine Finite.of_injective (fun ψ ↦ ψ.comp q) ?_
    intro ψ φ h
    apply ContinuousMonoidHom.ext
    intro a
    obtain ⟨b, rfl⟩ := hq a
    exact DFunLike.congr_fun h b
  let ψ := ProCGroups.QuotientGroup.liftₜ R (TopologicalAbelianization.lift χ)
    (sigmaResidualCore_le_ker_padicCharacter σ ℓ hℓ (TopologicalAbelianization.lift χ))
  refine padicCharacter_eq_one_of_fixed_eq_one ℓ K _ hf ψ ?_ (q x)
  intro a
  obtain ⟨b, rfl⟩ := hq a
  exact hχ b

end ProCGroups.Abelian
