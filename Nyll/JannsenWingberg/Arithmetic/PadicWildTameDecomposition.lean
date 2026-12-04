/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionTameComparison
public import Nyll.JannsenWingberg.Arithmetic.LocalTameSection
public import Nyll.ProCGroups.GroupTheory.SplitSemidirect
import Nyll.JannsenWingberg.Arithmetic.PadicIntegerRingBase

/-! # Wild inertia and the tame factor of a p-adic absolute Galois group -/

public section

namespace JannsenWingberg

open SchemeTheory
open scoped ValuativeRel

/-- The absolute Galois group of a finite extension of ℚₚ is the semidirect product
of its original wild inertia and the tame presentation at the residue cardinality.
The section in the multiplication formula lifts the marked Frobenius and tame inertia. -/
theorem exists_padicFiniteExtension_wildTame_semidirectProduct_equiv
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (Q : Ideal (normalizationCommAlgCat 𝒪[K] Ω).carrier) [Q.IsMaximal] :
    let : IsLocalRing (normalizationCommAlgCat 𝒪[K] Ω).carrier := localNormalization_isLocalRing K Ω
    let : Fintype 𝓀[K] := Fintype.ofFinite _
    let f := Module.finrank 𝓀[ℚ_[p]] 𝓀[K]
    let T := TamePresentation.Carrier (p ^ f)
    let W := LocalTame.wildSubgroup 𝒪[K] K Ω Q
    ∃ s : T →ₜ* Gal(Ω/K),
      LocalTame.projection 𝒪[K] K Ω Q (s (TamePresentation.sigma (p ^ f))) =
        LocalTame.markedFrobenius 𝒪[K] K Ω Q ∧
      LocalTame.projection 𝒪[K] K Ω Q (s (TamePresentation.tau (p ^ f))) =
        LocalTame.markedInertia 𝒪[K] K Ω Q ∧
      ∃ (φ : T →* MulAut W) (e : W ⋊[φ] T ≃* Gal(Ω/K)),
        ∀ (w : W) (t : T), e ⟨w, t⟩ = w.1 * s t := by
  intro instLocal instFinite f T W
  let : CharP (IsLocalRing.ResidueField 𝒪[K]) p := padicIntegerRing_residueCharP p K
  have hf : 0 < f := (padicFiniteExtension_degree_formula p K).2.1
  obtain ⟨eT, hFrob, hInertia, _⟩ := exists_padicFiniteExtensionMarkedTameEquiv p K Ω Q
  let π := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
    (LocalTame.projection 𝒪[K] K Ω Q)
  obtain ⟨s, hs, hProj⟩ := LocalTame.exists_section_of_markedTameEquiv
    𝒪[K] K Ω Q p (p ^ f) (dvd_pow_self p hf.ne') eT
  refine ⟨s, (DFunLike.congr_fun hProj _).trans hFrob,
    (DFunLike.congr_fun hProj _).trans hInertia, ?_⟩
  have hKer : π.toMonoidHom.ker = W := LocalTame.markedProjection_ker 𝒪[K] K Ω Q (p ^ f) eT
  rw [← hKer]
  have hs' : π.toMonoidHom.comp s.toMonoidHom = MonoidHom.id T :=
    congrArg ContinuousMonoidHom.toMonoidHom hs
  exact ⟨_, ProCGroups.splitKernelSemidirectMulEquiv π.toMonoidHom s.toMonoidHom hs',
    ProCGroups.splitKernelSemidirectMulEquiv_apply π.toMonoidHom s.toMonoidHom hs'⟩

end JannsenWingberg
