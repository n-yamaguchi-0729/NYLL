/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionTwoLayerDual
public import Nyll.JannsenWingberg.Arithmetic.LocalTateInjection
public import Nyll.JannsenWingberg.Lifting.AbelianExtensionObstruction
public import Nyll.JannsenWingberg.Lifting.AmbientWildLift
public import Nyll.JannsenWingberg.Lifting.WildQuotientMarking
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePerfectness
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicOrientationFromDepth
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicCoordinates
public import Nyll.JannsenWingberg.Lifting.InvariantLayerDual
public import Nyll.ClassFieldTheory.Algebra.Brauer.Kummer
public import Nyll.JannsenWingberg.Arithmetic.PadicIntegerRingBase
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildGroup
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Ring.Parity

/-! # Actual higher two-step lifts for every finite p-adic extension -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory ContinuousCohomology TopRep ClassFieldTheory.Brauer LocalFieldTheory
open EtaleFundamentalGroups.Inertia SchemeTheory LowerQCentral CyclotomicMarking
open scoped ValuativeRel ContRepresentation

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- At the actual positive wild cyclotomic depth, every one-step lift above
an already surjective finite quotient extends by a second lower-Q layer,
retaining surjectivity and the full actual wild image. The depth and the
invariant dual surjectivity are supplied by the original finite local field. -/
theorem exists_padicFiniteExtensionClosure_twoStep_lift (hp2 : 2 < p)
    (K : Type) [Field K] [Algebra Kp K] [FiniteDimensional Kp K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation K)]
    [Algebra K Ωp] [IsScalarTower Kp K Ωp]
    (Qp : Ideal (normalizationCommAlgCat ℤ_[p] Ωp).carrier) [Qp.IsMaximal]
    (t : SeparableClosure K ≃ₐ[K] Ωp) :
    let _ : Algebra ℤ_[p] 𝒪[K] := padicIntegerRingAlgebra p K
    let _ : Algebra.IsIntegral ℤ_[p] 𝒪[K] := padicIntegerRingAlgebra_isIntegral p K
    let _ : IsScalarTower ℤ_[p] 𝒪[K] Ωp := padicIntegerRingAlgebra_isScalarTower p K Ωp
    let _ : IsGalois K Ωp := IsGalois.tower_top_of_isGalois Kp K Ωp
    let QK : Ideal (normalizationCommAlgCat 𝒪[K] Ωp).carrier :=
      Qp.comap (normalizationIntegralBaseRingEquiv ℤ_[p] 𝒪[K] Ωp).toRingHom
    let _ : QK.IsMaximal := (inferInstance : Qp.IsMaximal).comap_bijective
      (normalizationIntegralBaseRingEquiv ℤ_[p] 𝒪[K] Ωp).toRingHom
      (normalizationIntegralBaseRingEquiv ℤ_[p] 𝒪[K] Ωp).bijective
    let Qsep : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      QK.comap (t.restrictScalars 𝒪[K]).mapIntegralClosure.toRingHom
    let _ : Qsep.IsMaximal := (inferInstance : QK.IsMaximal).comap_bijective
      (t.restrictScalars 𝒪[K]).mapIntegralClosure.toRingHom
      (t.restrictScalars 𝒪[K]).mapIntegralClosure.bijective
    let Psep : Subgroup Gal(SeparableClosure K/K) :=
      (actualNormalizationWildSubgroup 𝒪[K] K (SeparableClosure K) Qsep).map
        (actualNormalizationInertiaInclusion 𝒪[K] K (SeparableClosure K) Qsep).hom'
    ∃ s : ℕ, 0 < s ∧
      (∀ n ≤ s, ∀ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ n) →
        ∀ g ∈ Psep, g ζ = ζ) ∧
      (∃ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ (s + 1)) ∧
        ∃ g ∈ Psep, g ζ ≠ ζ) ∧
      ∀ (H : Type) [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
        (W : Subgroup H) [W.Normal] (j : ℕ), IsPGroup p W → 1 ≤ j →
        ∀ (r : Gal(SeparableClosure K/K) →ₜ* H ⧸ ambientTerm W (p ^ s) j),
          Function.Surjective r →
          Psep.map r.toMonoidHom = W.map (QuotientGroup.mk' (ambientTerm W (p ^ s) j)) →
          (∃ r' : Gal(SeparableClosure K/K) →ₜ* H ⧸ ambientTerm W (p ^ s) (j + 1),
            (ambientTransition W (p ^ s) (Nat.le_succ j)).comp r' = r) →
          ∃ r'' : Gal(SeparableClosure K/K) →ₜ* H ⧸ ambientTerm W (p ^ s) (j + 2),
            (ambientTransition W (p ^ s) (Nat.le_add_right j 2)).comp r'' = r ∧
            Function.Surjective r'' ∧
            Psep.map r''.toMonoidHom =
              W.map (QuotientGroup.mk' (ambientTerm W (p ^ s) (j + 2))) := by
  intro instIntegerAlgebra instIntegral instIntegerTower instGalois QK instMaxQK
    Qsep instMaxQsep Psep
  have hAll := exists_padicFiniteExtensionClosure_twoLayerDual p hp2 K Qp t
  obtain ⟨s, hs, hFixed, hMoved, _, _, hAllDual⟩ := hAll
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Kp K).injective
  let : IsTopologicalGroup Gal(SeparableClosure K/K) :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  refine ⟨s, hs, hFixed, hMoved, ?_⟩
  intro H instGroupH instTopologyH instDiscreteH instFiniteH W instNormalW j hW hj r hr hWild hLift
  let S := ambientTerm W (p ^ s)
  let π (k : ℕ) := QuotientGroup.mk' (S k)
  let qB := ambientTransition W (p ^ s) (Nat.le_add_right j 2)
  let qA := ambientTransition W (p ^ s) (Nat.le_succ j)
  let k := ambientTransition W (p ^ s) (Nat.le_succ (j + 1))
  let : DiscreteTopology (H ⧸ S j) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let : DiscreteTopology (H ⧸ S (j + 1)) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let : DiscreteTopology (H ⧸ S (j + 2)) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let : IsMulCommutative qB.toMonoidHom.ker :=
    ambientTransitionKer_isMulCommutative W (p ^ s) hj (Nat.le_add_right j 2) le_rfl
  let : IsMulCommutative qA.toMonoidHom.ker :=
    ambientTransitionKer_isMulCommutative W (p ^ s) hj (Nat.le_succ j) (Nat.le_succ (j + 1))
  obtain ⟨sB, hsB⟩ :=
    (ambientTransition_surjective W (p ^ s) (Nat.le_add_right j 2)).hasRightInverse
  have hk (y : H ⧸ S (j + 2)) : qA (k y) = qB y :=
    DFunLike.congr_fun (ambientTransition_comp W (p ^ s) (Nat.le_succ j) (Nat.le_succ (j + 1))) y
  let sA := k ∘ sB
  have hsA (x : H ⧸ S j) : qA (sA x) = x := (hk (sB x)).trans (hsB x)
  let X := AbelianExtension.coefficient qB sB hsB
  let Y := AbelianExtension.coefficient qA sA hsA
  let B := TopRep.res r.toMonoidHom X
  let A := TopRep.res r.toMonoidHom Y
  let q₀ : X ⟶ Y := AbelianExtension.coefficientMap qB sB hsB qA sA hsA k hk (fun _ => rfl)
  let q : B ⟶ A := (TopRep.resFunctor r.toMonoidHom).map q₀
  let eB : Additive (TwoLayers (G := W) (p ^ s) j) ≃+ B :=
    (ambientTransitionKerEquiv W (p ^ s) (Nat.le_add_right j 2)).toAdditive
  let eA : Additive (Layer (G := W) (p ^ s) j) ≃+ A :=
    (ambientTransitionKerEquiv W (p ^ s) (Nat.le_succ j)).toAdditive
  have hq (x : term (G := W) (p ^ s) j) :
      q (eB (Additive.ofMul (QuotientGroup.mk' _ x))) =
        eA (Additive.ofMul (QuotientGroup.mk' _ x)) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change (q₀ (eB (Additive.ofMul (QuotientGroup.mk' _ x)))).toMul.val = _
    refine (AbelianExtension.coefficientMap_apply_val qB sB hsB qA sA hsA k hk (fun _ => rfl)
      (eB (Additive.ofMul (QuotientGroup.mk' _ x)))).trans ?_
    change k ((ambientTransitionKerEquiv W (p ^ s) (Nat.le_add_right j 2)
        (QuotientGroup.mk' _ x)).val) =
      (ambientTransitionKerEquiv W (p ^ s) (Nat.le_succ j) (QuotientGroup.mk' _ x)).val
    rw [ambientTransitionKerEquiv_mk, ambientTransitionKerEquiv_mk, ambientTransition_mk]
  let P := Psep
  let ψ := wildQuotientMarking P W (p ^ s) r.toMonoidHom hWild hj
  have hψ := wildQuotientMarking_surjective P W (p ^ s) r.toMonoidHom hWild hj
  have hAction (g : P) (w : W) (hgw : r g.val = (π j) (w : H))
      (x : term (G := W) (p ^ s) j) :
      B.ρ g.val (eB (Additive.ofMul (QuotientGroup.mk' _ x))) =
        eB (Additive.ofMul (QuotientGroup.mk' _ (MulAut.conjNormal w x))) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    have hEval := AbelianExtension.coefficient_action qB sB hsB ((π (j + 2)) (w : H))
      (eB (Additive.ofMul (QuotientGroup.mk' _ x)))
    have hevalQ : qB ((π (j + 2)) (w : H)) = r g.val :=
      (ambientTransition_mk W (p ^ s) (Nat.le_add_right j 2) (w : H)).trans hgw.symm
    have hConj := (congrArg (fun z => X.ρ z (eB (Additive.ofMul (QuotientGroup.mk' _ x))))
      hevalQ).symm.trans hEval
    refine (congrArg (fun y : X => y.toMul.val) hConj).trans ?_
    change (π (j + 2)) (w : H) *
      (ambientTransitionKerEquiv W (p ^ s) (Nat.le_add_right j 2) (QuotientGroup.mk' _ x)).val *
      ((π (j + 2)) (w : H))⁻¹ =
        (ambientTransitionKerEquiv W (p ^ s) (Nat.le_add_right j 2)
          (QuotientGroup.mk' _ (MulAut.conjNormal w x))).val
    rw [ambientTransitionKerEquiv_mk, ambientTransitionKerEquiv_mk, ← map_inv, ← map_mul, ← map_mul]
    rfl
  have hDual := hAllDual W hj ψ hψ A B q eA eB hq (by
    intro g c hc x
    have hg : r g.val ∈ W.map (π j) := hWild ▸ ⟨g.val, g.property, rfl⟩
    obtain ⟨w, hw, hgw⟩ := hg
    let v : W := ⟨w, hw⟩
    have hv := wildQuotientMarking_apply_of_eq P W (p ^ s) r.toMonoidHom hWild hj g v hgw.symm
    rw [hAction g v hgw.symm x]
    exact congrArg (fun y => eB (Additive.ofMul y))
      (twoLayers_conj_mk_eq_of_same_quotient (p ^ s) j (hv.symm.trans hc) x))
  let : Finite B := inferInstanceAs (Finite (Additive qB.toMonoidHom.ker))
  let : DiscreteTopology B := inferInstanceAs (DiscreteTopology (Additive qB.toMonoidHom.ker))
  let : DiscreteTopology A := inferInstanceAs (DiscreteTopology (Additive qA.toMonoidHom.ker))
  have hContinuous : Continuous (fun ga : Gal(SeparableClosure K/K) × B => B.ρ ga.1 ga.2) :=
    AbelianExtension.coefficient_action_continuous qB sB hsB r
  have hExponent (x : B) : (p ^ s) ^ 2 • x = 0 :=
    Additive.toMul.injective
      (ambientTransitionKer_pow_sq W (p ^ s) (Nat.le_add_right j 2) le_rfl x.toMul)
  let orderSquare : ℕ+ := ⟨(p ^ s) ^ 2, pow_pos (pow_pos (Fact.out : p.Prime).pos s) 2⟩
  have hOrder : (((p ^ s) ^ 2 : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have hPerfect := localTatePairingAdjoints_bijective K orderSquare B hOrder
    hContinuous hExponent
  have hInject := h2_map_injective_of_invariantDual_surjective K orderSquare q hOrder
    hPerfect.2.2.injective hDual
  obtain ⟨r'', hr''⟩ := AbelianExtension.exists_lift_of_lower_lift_of_h2_injective
    qB sB hsB r qA sA hsA k hk (fun _ => rfl) hLift hInject
  refine ⟨r'', hr'', ?_⟩
  exact surjective_and_wildImage_of_ambient_lift W hW (dvd_pow_self p hs.ne') hj
    (Nat.le_add_right j 2) P r r'' hr hr'' hWild

end JannsenWingberg.Arithmetic
