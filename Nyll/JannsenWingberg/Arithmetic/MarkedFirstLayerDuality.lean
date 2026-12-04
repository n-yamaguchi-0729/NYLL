/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedScalarTargetLift
public import Nyll.JannsenWingberg.Lifting.FirstLayerDuality
public import Nyll.JannsenWingberg.Lifting.ModelMarkedScalarRestriction
public import Nyll.JannsenWingberg.Lifting.SectionH1Action
public import Nyll.JannsenWingberg.Cohomology.UnramifiedBockstein
public import Nyll.JannsenWingberg.Arithmetic.MarkedEvaluationCharacter
public import Nyll.JannsenWingberg.Tame.TameCharacters
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Logic.Equiv.Option
import Mathlib.RepresentationTheory.Intertwining

/-! # Dualizing the marked degree-one comparison to the arithmetic first quotient -/

public section
noncomputable section

namespace JannsenWingberg.Arithmetic

open ClassFieldTower.ProP Model ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientFinite quotientProj quotientProj_apply)

attribute [local instance] continuousH1ZModModule

section IntegralFirstLayer

open scoped MonoidAlgebra

universe u v

variable (Q : ℕ+)
variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
  {T₀ : Type v} [Group T₀] [TopologicalSpace T₀]
  (π : E →ₜ* T₀) (s : T₀ →ₜ* E) (hs : π.comp s = ContinuousMonoidHom.id T₀)
  (J : OpenNormalSubgroup T₀)

local notation "R" => ZMod (Q : ℕ)
local notation "Δ" => T₀ ⧸ J.toSubgroup
local notation "Γ" => J.toSubgroup.comap π.toMonoidHom
local notation "H" => ContinuousH1ZMod (p := (Q : ℕ)) (G := Γ)
local notation "ρ" => sectionConjugationH1 (Q : ℕ) π s hs J.toSubgroup

/-- The actual marked plane and the same regular complement construct the finite
first quotient. The two distinguished coordinates are the original characters,
and inverse indexing of the regular basis is fixed before taking evaluation duals.
The same quotient has the prescribed action of every ambient group element. -/
theorem exists_integralMarkedFirstLayer_of_regularChart
    (χ : Δ →* Rˣ) {n d : ℕ}
    (κ : Fin d ≃ Option (Option (Fin n × Δ)))
    (a : Γ) (ν w : H) (b : H ≃ₗ[R] Module.Dual R H)
    (hνa : ν (Additive.ofMul a) = 1) (hAlt : ∀ x, b x x = 0)
    (hEval : ∀ x, b w x = x (Additive.ofMul a))
    (S : Subrepresentation ρ)
    (hS : S.toSubmodule = (b w).ker ⊓ (b.toLinearMap.flip ν).ker)
    (eS : S.toRepresentation.Equiv (Representation.free R Δ (Fin n)))
    (ePlane : (((Representation.trivial R Δ R).prod
      ((Algebra.lsmul R R R).toMonoidHom.comp ((Units.coeHom R).comp χ⁻¹))).prod
        S.toRepresentation).Equiv ρ)
    (hChart : ∀ x, ePlane x = x.1.1 • ν + x.1.2 • w + x.2.val) :
    ∃ r : Γ →ₜ* Multiplicative (Fin d → R), Function.Surjective r ∧
      r.toMonoidHom.ker = closedPowerCommutator (Q : ℕ) Γ ∧
      (∀ x : Γ, (r x).toAdd (κ.symm none) = ν (Additive.ofMul x)) ∧
      (∀ x : Γ, (r x).toAdd (κ.symm (some none)) = w (Additive.ofMul x)) ∧
      (∀ (i : Fin n) (δ : Δ) (x : Γ),
        (r x).toAdd (κ.symm (some (some (i, δ)))) =
          (eS.symm (Finsupp.single i (MonoidAlgebra.single δ⁻¹ (1 : R)))).val
            (Additive.ofMul x)) ∧
      r a = Multiplicative.ofAdd (Pi.single (κ.symm none) (1 : R)) ∧
      (∀ (g : E) (x : Γ),
        (r (MulAut.conjNormal g x)).toAdd (κ.symm none) =
          (r x).toAdd (κ.symm none)) ∧
      (∀ (g : E) (x : Γ),
        (r (MulAut.conjNormal g x)).toAdd (κ.symm (some none)) =
          (χ (quotientProj J (π g)) : R) * (r x).toAdd (κ.symm (some none))) ∧
      (∀ (g : E) (i : Fin n) (δ : Δ) (x : Γ),
        (r (MulAut.conjNormal g x)).toAdd (κ.symm (some (some (i, δ)))) =
          (r x).toAdd (κ.symm (some (some (i, δ * quotientProj J (π g)))))) ∧
      ∃ c : Module.Dual R (Fin d → R) ≃ₗ[R] H,
        ∀ (l : Module.Dual R (Fin d → R)) (x : Γ),
          c l (Additive.ofMul x) = l (r x).toAdd := by
  classical
  let : CompactSpace Γ :=
    isCompact_iff_compactSpace.mp (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
  let I := Fin n × Δ
  let indexInv : I ≃ I := (Equiv.refl (Fin n)).prodCongr (Equiv.inv Δ)
  let bReg : Module.Basis I R (Fin n →₀ R[Δ]) :=
    (Finsupp.basis fun _ : Fin n => MonoidAlgebra.basis Δ R).reindex
      ((Equiv.sigmaEquivProd (Fin n) Δ).trans indexInv)
  have hbReg (i : Fin n) (δ : Δ) :
      bReg (i, δ) = Finsupp.single i (MonoidAlgebra.single δ⁻¹ (1 : R)) := by
    rw [Module.Basis.reindex_apply]
    change (Finsupp.basis fun _ : Fin n => MonoidAlgebra.basis Δ R) ⟨i, δ⁻¹⟩ = _
    simpa only [MonoidAlgebra.basis_apply] using
      congrFun (Finsupp.coe_basis fun _ : Fin n => MonoidAlgebra.basis Δ R) ⟨i, δ⁻¹⟩
  let bS : Module.Basis I R S.toSubmodule := bReg.map eS.symm.toLinearEquiv
  let bLine : Module.Basis PUnit.{1} R R := Module.Basis.singleton PUnit.{1} R
  let bProd : Module.Basis ((PUnit.{1} ⊕ PUnit.{1}) ⊕ I) R
      ((R × R) × S.toSubmodule) := (bLine.prod bLine).prod bS
  let optionSplit : Option I ≃ PUnit.{1} ⊕ I :=
    (Equiv.optionEquivSumPUnit.{0} I).trans (Equiv.sumComm I PUnit.{1})
  let outerSplit : Option (Option I) ≃ PUnit.{1} ⊕ Option I :=
    (Equiv.optionEquivSumPUnit.{0} (Option I)).trans
      (Equiv.sumComm (Option I) PUnit.{1})
  let index : Option (Option I) ≃ (PUnit.{1} ⊕ PUnit.{1}) ⊕ I :=
    (outerSplit.trans ((Equiv.refl PUnit.{1}).sumCongr optionSplit)).trans
      (Equiv.sumAssoc PUnit.{1} PUnit.{1} I).symm
  let B : Module.Basis (Fin d) R H :=
    (bProd.map ePlane.toLinearEquiv).reindex (κ.trans index).symm
  have hB (o : Option (Option I)) :
      B (κ.symm o) = ePlane (bProd (index o)) := by
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    change ePlane (bProd (index (κ (κ.symm o)))) = ePlane (bProd (index o))
    rw [κ.apply_symm_apply]
  have hProd₀ : bProd (.inl (.inl PUnit.unit)) = ((1, 0), 0) := by
    simp only [bProd, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply, bLine, Module.Basis.singleton_apply]
  have hProd₁ : bProd (.inl (.inr PUnit.unit)) = ((0, 1), 0) := by
    simp only [bProd, Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, bLine,
      Module.Basis.singleton_apply]
  have hProdS (i : I) : bProd (.inr i) = ((0, 0), bS i) := by
    simp only [bProd, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
      LinearMap.inr_apply]
    rfl
  have hPlane₀ : ePlane ((1, 0), 0) = ν := by
    simpa only [one_smul, zero_smul, Submodule.coe_zero, add_zero] using
      hChart ((1, 0), 0)
  have hPlane₁ : ePlane ((0, 1), 0) = w := by
    simpa only [zero_smul, one_smul, Submodule.coe_zero, zero_add, add_zero] using
      hChart ((0, 1), 0)
  have hPlaneS (x : S.toSubmodule) : ePlane ((0, 0), x) = x.val := by
    simpa only [zero_smul, zero_add] using hChart ((0, 0), x)
  have hB₀ : B (κ.symm none) = ν := (hB none).trans (by
    change ePlane (bProd (.inl (.inl PUnit.unit))) = ν
    rw [hProd₀]
    exact hPlane₀)
  have hB₁ : B (κ.symm (some none)) = w := (hB (some none)).trans (by
    change ePlane (bProd (.inl (.inr PUnit.unit))) = w
    rw [hProd₁]
    exact hPlane₁)
  have hBS (i : Fin n) (δ : Δ) : B (κ.symm (some (some (i, δ)))) =
      (eS.symm (Finsupp.single i (MonoidAlgebra.single δ⁻¹ (1 : R)))).val := by
    rw [hB]
    change ePlane (bProd (.inr (i, δ))) = _
    rw [hProdS, hPlaneS]
    have hm : bS (i, δ) = eS.symm (bReg (i, δ)) :=
      Module.Basis.map_apply bReg eS.symm.toLinearEquiv (i, δ)
    rw [hm, hbReg]
  have hBasis (i : Fin d) : B.equivFun.symm (Pi.basisFun R (Fin d) i) = B i := by
    rw [Pi.basisFun_apply, ← congrFun (Module.Basis.coe_ofEquivFun B.equivFun) i,
      Module.Basis.ofEquivFun_equivFun]
  obtain ⟨r, hr, hValues, c, hc⟩ := exists_integralFirstLayer_dualMap Q B.equivFun
  have hValue (i : Fin d) (x : Γ) : (r x).toAdd i = B i (Additive.ofMul x) :=
    (hValues i x).trans (congrArg (fun z : H => z (Additive.ofMul x)) (hBasis i))
  have h₀ (x : Γ) : (r x).toAdd (κ.symm none) = ν (Additive.ofMul x) := by
    rw [hValue, hB₀]
  have h₁ (x : Γ) : (r x).toAdd (κ.symm (some none)) = w (Additive.ofMul x) := by
    rw [hValue, hB₁]
  have hReg (i : Fin n) (δ : Δ) (x : Γ) :
      (r x).toAdd (κ.symm (some (some (i, δ)))) =
        (eS.symm (Finsupp.single i (MonoidAlgebra.single δ⁻¹ (1 : R)))).val
          (Additive.ofMul x) := by
    rw [hValue, hBS]
  have hwA : w (Additive.ofMul a) = 0 := (hEval w).symm.trans (hAlt w)
  have hSA (x : S.toSubmodule) : x.val (Additive.ofMul a) = 0 := by
    have hx : x.val ∈ (b w).ker ⊓ (b.toLinearMap.flip ν).ker := hS ▸ x.property
    exact (hEval x.val).symm.trans hx.1
  have hFrob : r a = Multiplicative.ofAdd (Pi.single (κ.symm none) (1 : R)) := by
    apply Multiplicative.toAdd.injective
    funext j
    obtain ⟨o, rfl⟩ := κ.symm.surjective j
    change (r a).toAdd (κ.symm o) =
      Pi.single (M := fun _ : Fin d => R) (κ.symm none) 1 (κ.symm o)
    cases o with
    | none => rw [h₀, hνa, Pi.single_eq_same]
    | some o =>
        have hne : κ.symm (some o) ≠ κ.symm none := by
          intro h
          have he := κ.symm.injective h
          cases he
        rw [Pi.single_eq_of_ne hne]
        cases o with
        | none => exact (h₁ a).trans hwA
        | some i => exact (hReg i.1 i.2 a).trans (hSA _)
  have hPlaneAction (δ : Δ) (x : (R × R) × S.toSubmodule) :
      ePlane ((x.1.1, (↑((χ δ)⁻¹) : R) * x.1.2), S.toRepresentation δ x.2) =
        ρ δ (ePlane x) :=
    DFunLike.congr_fun (ePlane.isIntertwining' δ) x
  have hνAction (δ : Δ) : ρ δ ν = ν := by
    simpa only [mul_zero, map_zero, hPlane₀] using
      (hPlaneAction δ ((1, 0), 0)).symm
  have hwAction (δ : Δ) : ρ δ⁻¹ w = (χ δ : R) • w := by
    have h := hPlaneAction δ⁻¹ ((0, 1), 0)
    rw [map_inv, inv_inv, mul_one, map_zero, hPlane₁] at h
    exact h.symm.trans (by
      simpa only [zero_smul, zero_add, Submodule.coe_zero, add_zero] using
        hChart ((0, (χ δ : R)), 0))
  have hRegAction (γ δ : Δ) (i : Fin n) :
      ρ γ⁻¹ (eS.symm (Finsupp.single i (MonoidAlgebra.single δ⁻¹ (1 : R)))).val =
        (eS.symm
          (Finsupp.single i (MonoidAlgebra.single (δ * γ)⁻¹ (1 : R)))).val := by
    have h : eS.symm ((Representation.free R Δ (Fin n) γ⁻¹)
        (Finsupp.single i (MonoidAlgebra.single δ⁻¹ (1 : R)))) =
        S.toRepresentation γ⁻¹
          (eS.symm (Finsupp.single i (MonoidAlgebra.single δ⁻¹ (1 : R)))) :=
      DFunLike.congr_fun (eS.symm.isIntertwining' γ⁻¹)
        (Finsupp.single i (MonoidAlgebra.single δ⁻¹ (1 : R)))
    rw [Representation.free_single_single] at h
    have hv := congrArg (fun z : S.toSubmodule => z.val) h
    change (eS.symm
      (Finsupp.single i (MonoidAlgebra.single (γ⁻¹ * δ⁻¹) (1 : R)))).val =
        ρ γ⁻¹ (eS.symm (Finsupp.single i (MonoidAlgebra.single δ⁻¹ (1 : R)))).val at hv
    simpa only [mul_inv_rev] using hv.symm
  have hSmul (c : R) (z : H) (x : Γ) :
      (c • z) (Additive.ofMul x) = c * z (Additive.ofMul x) :=
    ZMod.map_smul
      ({ toFun := fun h : H => h (Additive.ofMul x)
         map_zero' := rfl
         map_add' := fun _ _ => rfl } : H →+ R) c z
  have hSection (t : T₀) (z : H) (x : Γ) :
      z (Additive.ofMul (MulAut.conjNormal (s t) x)) =
        (ρ (quotientProj J t)⁻¹ z) (Additive.ofMul x) := by
    have h := sectionConjugationH1_apply (Q : ℕ) π s hs J.toSubgroup t⁻¹ z x
    rw [inv_inv] at h
    change (ρ (quotientProj J t⁻¹) z) (Additive.ofMul x) = _ at h
    rw [map_inv] at h
    exact h.symm
  have hInner (z x : Γ) : r (MulAut.conjNormal z.val x) = r x := by
    change r (z * x * z⁻¹) = r x
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  have hAmbient (g : E) (x : Γ) :
      r (MulAut.conjNormal g x) = r (MulAut.conjNormal (s (π g)) x) := by
    let z : Γ := ⟨g * (s (π g))⁻¹, by
      change π (g * (s (π g))⁻¹) ∈ J.toSubgroup
      rw [map_mul, map_inv,
        show π (s (π g)) = π g from DFunLike.congr_fun hs (π g), mul_inv_cancel]
      exact J.toSubgroup.one_mem⟩
    have hg : g = z.val * s (π g) := by
      change g = (g * (s (π g))⁻¹) * s (π g)
      rw [mul_assoc, inv_mul_cancel, mul_one]
    calc
      r (MulAut.conjNormal g x) = r (MulAut.conjNormal (z.val * s (π g)) x) :=
        congrArg (fun t : E => r (MulAut.conjNormal t x)) hg
      _ = r (MulAut.conjNormal z.val (MulAut.conjNormal (s (π g)) x)) := by
        rw [map_mul, MulAut.mul_apply]
      _ = r (MulAut.conjNormal (s (π g)) x) := hInner z _
  have hνConj (g : E) (x : Γ) :
      (r (MulAut.conjNormal g x)).toAdd (κ.symm none) =
        (r x).toAdd (κ.symm none) := by
    calc
      (r (MulAut.conjNormal g x)).toAdd (κ.symm none) =
          (r (MulAut.conjNormal (s (π g)) x)).toAdd (κ.symm none) :=
        congrArg (fun y : Multiplicative (Fin d → R) => y.toAdd (κ.symm none))
          (hAmbient g x)
      _ = ν (Additive.ofMul (MulAut.conjNormal (s (π g)) x)) := h₀ _
      _ = (ρ (quotientProj J (π g))⁻¹ ν) (Additive.ofMul x) := hSection (π g) ν x
      _ = ν (Additive.ofMul x) :=
        congrArg (fun z : H => z (Additive.ofMul x))
          (hνAction (quotientProj J (π g))⁻¹)
      _ = (r x).toAdd (κ.symm none) := (h₀ x).symm
  have hwConj (g : E) (x : Γ) :
      (r (MulAut.conjNormal g x)).toAdd (κ.symm (some none)) =
        (χ (quotientProj J (π g)) : R) * (r x).toAdd (κ.symm (some none)) := by
    calc
      (r (MulAut.conjNormal g x)).toAdd (κ.symm (some none)) =
          (r (MulAut.conjNormal (s (π g)) x)).toAdd (κ.symm (some none)) :=
        congrArg (fun y : Multiplicative (Fin d → R) =>
          y.toAdd (κ.symm (some none))) (hAmbient g x)
      _ = w (Additive.ofMul (MulAut.conjNormal (s (π g)) x)) := h₁ _
      _ = (ρ (quotientProj J (π g))⁻¹ w) (Additive.ofMul x) := hSection (π g) w x
      _ = ((χ (quotientProj J (π g)) : R) • w) (Additive.ofMul x) :=
        congrArg (fun z : H => z (Additive.ofMul x)) (hwAction (quotientProj J (π g)))
      _ = (χ (quotientProj J (π g)) : R) * w (Additive.ofMul x) := hSmul _ w x
      _ = (χ (quotientProj J (π g)) : R) * (r x).toAdd (κ.symm (some none)) :=
        congrArg (fun z : R => (χ (quotientProj J (π g)) : R) * z) (h₁ x).symm
  have hRegConj (g : E) (i : Fin n) (δ : Δ) (x : Γ) :
      (r (MulAut.conjNormal g x)).toAdd (κ.symm (some (some (i, δ)))) =
        (r x).toAdd (κ.symm (some (some (i, δ * quotientProj J (π g))))) := by
    calc
      (r (MulAut.conjNormal g x)).toAdd (κ.symm (some (some (i, δ)))) =
          (r (MulAut.conjNormal (s (π g)) x)).toAdd (κ.symm (some (some (i, δ)))) :=
        congrArg (fun y : Multiplicative (Fin d → R) =>
          y.toAdd (κ.symm (some (some (i, δ))))) (hAmbient g x)
      _ = (eS.symm (Finsupp.single i (MonoidAlgebra.single δ⁻¹ (1 : R)))).val
          (Additive.ofMul (MulAut.conjNormal (s (π g)) x)) := hReg i δ _
      _ = (ρ (quotientProj J (π g))⁻¹
          (eS.symm (Finsupp.single i (MonoidAlgebra.single δ⁻¹ (1 : R)))).val)
            (Additive.ofMul x) := hSection (π g) _ x
      _ = (eS.symm (Finsupp.single i
          (MonoidAlgebra.single (δ * quotientProj J (π g))⁻¹ (1 : R)))).val
            (Additive.ofMul x) :=
        congrArg (fun z : H => z (Additive.ofMul x))
          (hRegAction (quotientProj J (π g)) δ i)
      _ = (r x).toAdd (κ.symm (some (some (i, δ * quotientProj J (π g))))) :=
        (hReg i (δ * quotientProj J (π g)) x).symm
  exact ⟨r, hr, integralFirstLayer_ker_eq_closedPowerCommutator Q r c hc,
    h₀, h₁, hReg, hFrob, hνConj, hwConj, hRegConj, c, hc⟩

end IntegralFirstLayer

section IntegralRelationCoefficients

open ClassFieldTower.Cohomology ClassFormation

variable (Q : ℕ+) {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] {d : ℕ}

local notation "R" => ZMod (Q : ℕ)
local notation "H" => ContinuousH1ZMod (p := (Q : ℕ)) (G := G)
local notation "P" => Subtype (fun t : Fin d × Fin d => Prod.fst t < Prod.snd t)

/-- The same evaluation duality identifies every coefficient of the actual
second-layer relation. The original integral degree and square character give
the two zero power coefficients; the marked cup is minus one by evaluation and
alternation of the same perfect pairing. -/
theorem integralMarkedFirstLayer_relation_coefficients
    (r : G →ₜ* Multiplicative (Fin d → R))
    (c : Module.Dual R (Fin d → R) ≃ₗ[R] H)
    (hc : ∀ (l : Module.Dual R (Fin d → R)) (x : G),
      c l (Additive.ofMul x) = l (r x).toAdd)
    (i₀ i₁ : Fin d) (d₀ : Additive G →ₜ+ ZHat)
    (z : ContinuousH1ZMod (p := (Q : ℕ) ^ 2) (G := G))
    (a : G) (hda : d₀ (Additive.ofMul a) = 1)
    (tr : continuousCohomologyZModPLifted (Q : ℕ) G 2 ≃+ R)
    (b : H ≃ₗ[R] Module.Dual R H)
    (hCup : ∀ x y, b x y =
      tr (continuousH1CupProductLifted (p := (Q : ℕ)) (G := G) x y))
    (hAlt : ∀ x, b x x = 0) :
    let ν : H := (zHatReduction (Q : ℕ) Q.pos).comp d₀
    let w : H :=
      reduceZModCharacter (dvd_pow_self (Q : ℕ) (by decide : (2 : ℕ) ≠ 0)) z
    (∀ x : H, b w x = x (Additive.ofMul a)) →
    (∀ x : G, (r x).toAdd i₀ = ν (Additive.ofMul x)) →
    (∀ x : G, (r x).toAdd i₁ = w (Additive.ofMul x)) →
    let chars (i : Fin d) :=
      continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter i)
    let rel : (Fin d ⊕ P) → R :=
      Sum.elim (fun i => tr (integralBockstein Q (chars i)))
        (fun t => tr (continuousH1CupClassLifted (chars t.1.1) (chars t.1.2)))
    (∀ i, chars i = c (LinearMap.proj i)) ∧
      chars i₀ = ν ∧ chars i₁ = w ∧
      (∀ i, rel (Sum.inl i) = tr (integralBockstein Q (c (LinearMap.proj i)))) ∧
      (∀ t : P, rel (Sum.inr t) =
        b (c (LinearMap.proj t.1.1)) (c (LinearMap.proj t.1.2))) ∧
      rel (Sum.inl i₀) = 0 ∧ rel (Sum.inl i₁) = 0 ∧
      ∀ hi : i₀ < i₁, rel (Sum.inr ⟨(i₀, i₁), hi⟩) = -1 := by
  intro ν w hEval h₀ h₁ chars rel
  have hChars (i : Fin d) : chars i = c (LinearMap.proj i) := by
    apply ContinuousAddMonoidHom.ext
    intro x
    change continuousH1ZModRestriction (p := (Q : ℕ)) r
      (finiteCoordinateCharacter i) x = _
    rw [continuousH1ZModRestriction_apply, finiteCoordinateCharacter_apply]
    exact (hc (LinearMap.proj i) x.toMul).symm
  have hChar₀ : chars i₀ = ν := by
    apply ContinuousAddMonoidHom.ext
    intro x
    change continuousH1ZModRestriction (p := (Q : ℕ)) r
      (finiteCoordinateCharacter i₀) x = _
    rw [continuousH1ZModRestriction_apply, finiteCoordinateCharacter_apply]
    exact h₀ x.toMul
  have hChar₁ : chars i₁ = w := by
    apply ContinuousAddMonoidHom.ext
    intro x
    change continuousH1ZModRestriction (p := (Q : ℕ)) r
      (finiteCoordinateCharacter i₁) x = _
    rw [continuousH1ZModRestriction_apply, finiteCoordinateCharacter_apply]
    exact h₁ x.toMul
  have hνB : integralBockstein Q ν = 0 :=
    integralBockstein_zHatReduction_eq_zero Q d₀
  have hwB : integralBockstein Q w = 0 :=
    (exists_integralSquare_characterLift_iff_bockstein_eq_zero Q w).mp
      ⟨z, fun _ => rfl⟩
  have hνa : ν (Additive.ofMul a) = 1 := by
    change zHatReduction (Q : ℕ) Q.pos (d₀ (Additive.ofMul a)) = 1
    rw [hda]
    exact zHatReduction_one _ _
  have hAlt' : b.toLinearMap.IsAlt := hAlt
  have hMarked : b ν w = -1 :=
    (LinearMap.BilinForm.IsAlt.neg_eq hAlt' w ν).symm.trans
      (congrArg Neg.neg ((hEval ν).trans hνa))
  have hCupClass (x y : H) : tr (continuousH1CupClassLifted x y) = b x y := by
    rw [← continuousH1CupProductLifted_apply]
    exact (hCup x y).symm
  refine ⟨hChars, hChar₀, hChar₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact congrArg (fun x : H => tr (integralBockstein Q x)) (hChars i)
  · intro t
    exact (hCupClass (chars t.1.1) (chars t.1.2)).trans
      (congrArg₂ (fun x y : H => b x y) (hChars t.1.1) (hChars t.1.2))
  · change tr (integralBockstein Q (chars i₀)) = 0
    rw [hChar₀, hνB, map_zero]
  · change tr (integralBockstein Q (chars i₁)) = 0
    rw [hChar₁, hwB, map_zero]
  · intro _
    change tr (continuousH1CupClassLifted (chars i₀) (chars i₁)) = -1
    rw [hChar₀, hChar₁]
    exact (hCupClass ν w).trans hMarked

end IntegralRelationCoefficients

/-- In the same finite first quotient, the image of the actual wild kernel is
exactly the kernel of its normalized unramified coordinate. The tame character
count supplies the reverse inclusion through the original section. -/
theorem integralMarkedFirstLayer_wild_image
    (p q m : ℕ) [Fact p.Prime] (hpq : p ∣ q)
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →ₜ* TamePresentation.Carrier q) (s : TamePresentation.Carrier q →ₜ* E)
    (hs : π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier q))
    (J : OpenNormalSubgroup (TamePresentation.Carrier q)) {d : ℕ}
    (r : J.toSubgroup.comap π.toMonoidHom →ₜ* Multiplicative (Fin d → ZMod (p ^ m)))
    (hr : Function.Surjective r) (i₀ : Fin d)
    (ν : ContinuousH1ZMod (p := p ^ m) (G := J.toSubgroup))
    (a : J.toSubgroup) (hνa : ν (Additive.ofMul a) = 1)
    (hCoordinate : ∀ x : J.toSubgroup.comap π.toMonoidHom,
      (r x).toAdd i₀ = ν (Additive.ofMul ⟨π x.val, x.property⟩)) :
    (π.toMonoidHom.ker.comap (J.toSubgroup.comap π.toMonoidHom).subtype).map
        r.toMonoidHom =
      (characterOfH1 (finiteCoordinateCharacter (p := p ^ m) i₀)).toMonoidHom.ker := by
  let R := ZMod (p ^ m)
  let Γ := J.toSubgroup.comap π.toMonoidHom
  let HJ := ContinuousH1ZMod (p := p ^ m) (G := J.toSubgroup)
  let evAt (j : J.toSubgroup) : HJ →ₗ[R] R :=
    ({ toFun := fun c : HJ => c (Additive.ofMul j)
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : HJ →+ R).toZModLinearMap (p ^ m)
  let ev := evAt a
  have hCard : Nat.card HJ = p ^ m :=
    (Nat.card_congr h1CharacterEquiv).trans
      (TamePresentation.card_openSubgroup_integral_characters p q m hpq J.toOpenSubgroup)
  let : Finite HJ := Nat.finite_of_card_ne_zero
    (hCard ▸ pow_ne_zero m (Fact.out : p.Prime).ne_zero)
  have hSurj : Function.Surjective ev := by
    intro c
    refine ⟨c • ν, ?_⟩
    rw [map_smul]
    change c * ν (Additive.ofMul a) = c
    rw [hνa, mul_one]
  have hInj : Function.Injective ev :=
    (hSurj.bijective_of_nat_card_le (by rw [hCard, Nat.card_zmod])).1
  have hLine (c : HJ) : c = ev c • ν := by
    apply hInj
    rw [map_smul]
    change ev c = ev c * ν (Additive.ofMul a)
    rw [hνa, mul_one]
  let sJ : J.toSubgroup →ₜ* Γ := markedTameSectionRestriction q π s hs J
  let rJ := r.comp sJ
  have hSection (j : J.toSubgroup) (hj : ν (Additive.ofMul j) = 0) : r (sJ j) = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    let c : HJ := ClassFieldTower.Cohomology.continuousH1ZModRestriction
      (p := p ^ m) rJ (finiteCoordinateCharacter i)
    have hc := congrArg (evAt j) (hLine c)
    rw [map_smul] at hc
    change c (Additive.ofMul j) = ev c * ν (Additive.ofMul j) at hc
    change (r (sJ j)).toAdd i = 0
    have hci : c (Additive.ofMul j) = (r (sJ j)).toAdd i :=
      (ClassFieldTower.Cohomology.continuousH1ZModRestriction_apply
        (p := p ^ m) rJ (finiteCoordinateCharacter i) (Additive.ofMul j)).trans
        (finiteCoordinateCharacter_apply i (Additive.ofMul (rJ j)))
    exact hci.symm.trans (hc.trans (by rw [hj, mul_zero]))
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply Multiplicative.toAdd.injective
    change finiteCoordinateCharacter (p := p ^ m) i₀ (Additive.ofMul (r x)) = 0
    rw [finiteCoordinateCharacter_apply]
    change (r x).toAdd i₀ = 0
    rw [hCoordinate]
    have hxπ : π x.val = 1 := MonoidHom.mem_ker.mp hx
    have hj : (⟨π x.val, x.property⟩ : J.toSubgroup) = 1 := Subtype.ext hxπ
    rw [hj]
    exact map_zero ν
  · intro v hv
    obtain ⟨x, rfl⟩ := hr v
    have hx := congrArg (Multiplicative.toAdd (α := R)) (MonoidHom.mem_ker.mp hv)
    change finiteCoordinateCharacter (p := p ^ m) i₀ (Additive.ofMul (r x)) = 0 at hx
    rw [finiteCoordinateCharacter_apply] at hx
    change (r x).toAdd i₀ = 0 at hx
    let j : J.toSubgroup := ⟨π x.val, x.property⟩
    have hj : ν (Additive.ofMul j) = 0 := (hCoordinate x).symm.trans hx
    let y : Γ := x * (sJ j)⁻¹
    have hy : y ∈ π.toMonoidHom.ker.comap Γ.subtype := by
      change π (x.val * (s j.val)⁻¹) = 1
      rw [map_mul, map_inv, show π (s j.val) = j.val from DFunLike.congr_fun hs j.val]
      exact mul_inv_cancel _
    refine ⟨y, hy, ?_⟩
    change r (x * (sJ j)⁻¹) = r x
    rw [map_mul, map_inv, hSection j hj, inv_one, mul_one]

section IntegralScalarComparison

universe u₁ v₁ w₁

variable (Q : ℕ+) (n : ℕ)
variable {GAr : Type u₁} [Group GAr] [TopologicalSpace GAr] [IsTopologicalGroup GAr]
  {GModel : Type v₁} [Group GModel] [TopologicalSpace GModel] [IsTopologicalGroup GModel]
  {T₀ : Type w₁} [Group T₀] [TopologicalSpace T₀]
  (πAr : GAr →ₜ* T₀) (sAr : T₀ →ₜ* GAr)
  (hsAr : πAr.comp sAr = ContinuousMonoidHom.id T₀)
  (πModel : GModel →ₜ* T₀) (sModel : T₀ →ₜ* GModel)
  (hsModel : πModel.comp sModel = ContinuousMonoidHom.id T₀)
  (J : OpenNormalSubgroup T₀) [Finite (T₀ ⧸ J.toSubgroup)]

local notation "R" => ZMod (Q : ℕ)
local notation "Δ" => T₀ ⧸ J.toSubgroup
local notation "I" => Fin n × Δ
local notation "M" => R × (R × (I → R))
local notation "ΓAr" => J.toSubgroup.comap πAr.toMonoidHom
local notation "ΓModel" => J.toSubgroup.comap πModel.toMonoidHom
local notation "HAr" => ContinuousH1ZMod (p := (Q : ℕ)) (G := ΓAr)
local notation "HModel" => ContinuousH1ZMod (p := (Q : ℕ)) (G := ΓModel)
local notation "ρAr" => sectionConjugationH1 (Q : ℕ) πAr sAr hsAr J.toSubgroup
local notation "ρModel" => sectionConjugationH1 (Q : ℕ) πModel sModel hsModel J.toSubgroup

/-- Dualize the actual integral comparison into the same scalar target coordinates.
The original model map fixes inverse indexing of every regular coordinate. Its
marked point, both scalar characters, and right translation are transported through
the given representation equivalence without changing either ambient section. -/
theorem exists_integral_scalarFirstLayerMatches_of_h1Equiv
    (r : ΓModel →ₜ* ScalarFirstCoordinates (Q : ℕ) I) (hr : Function.Surjective r)
    (aAr : ΓAr) (aModel : ΓModel) (hPoint : r aModel = (Multiplicative.ofAdd 1, 1))
    (ν w : HAr) (e : Representation.Equiv ρModel ρAr)
    (hPointEval : ∀ c : HModel, e c (Additive.ofMul aAr) = c (Additive.ofMul aModel))
    (hν : e (scalarFirstLayerCharacter (Q : ℕ) r
      (LinearMap.fst R R (R × (I → R)))) = ν)
    (hw : e (scalarFirstLayerCharacter (Q : ℕ) r
      ((LinearMap.fst R R (I → R)).comp (LinearMap.snd R R (R × (I → R))))) = w)
    (hRegular : ∀ (t : T₀) (x : ΓModel) (i : I),
      (r (MulAut.conjNormal (sModel t) x)).2.toAdd.2 i =
        (r x).2.toAdd.2 (i.1, i.2 * quotientProj J t)) :
    ∃ f : ΓAr →ₜ* ScalarFirstCoordinates (Q : ℕ) I, Function.Surjective f ∧
      f aAr = (Multiplicative.ofAdd 1, 1) ∧
      (∀ x : ΓAr, ((f x).1.toAdd, (f x).2.toAdd.1) =
        (ν (Additive.ofMul x), w (Additive.ofMul x))) ∧
      (∀ (t : T₀) (x : ΓAr) (i : I),
        (f (MulAut.conjNormal (sAr t) x)).2.toAdd.2 i =
          (f x).2.toAdd.2 (i.1, i.2 * quotientProj J t)) ∧
      ∀ (l : Module.Dual R M) (x : ΓAr),
        l (scalarFirstAdditiveCoordinates (Q : ℕ) (f x)) =
          e (scalarFirstLayerCharacter (Q : ℕ) r l) (Additive.ofMul x) := by
  let : NeZero (Q : ℕ) := ⟨Q.pos.ne'⟩
  let : Module.Finite R M := Module.Finite.of_finite
  let unram : Module.Dual R M := LinearMap.fst R R (R × (I → R))
  let cycl : Module.Dual R M :=
    (LinearMap.fst R R (I → R)).comp (LinearMap.snd R R (R × (I → R)))
  obtain ⟨f, hSurj, hDual⟩ := exists_scalarFirstLayer_dualMap (Q : ℕ) r hr e.toLinearEquiv
  have hPointEq : f aAr = r aModel := by
    change scalarFirstAdditiveCoordinates (Q : ℕ) (f aAr) =
      scalarFirstAdditiveCoordinates (Q : ℕ) (r aModel)
    apply (Module.evalEquiv R M).injective
    ext l
    change l (scalarFirstAdditiveCoordinates (Q : ℕ) (f aAr)) =
      l (scalarFirstAdditiveCoordinates (Q : ℕ) (r aModel))
    rw [hDual, Representation.Equiv.toLinearEquiv_apply,
      Representation.Equiv.coe_toIntertwiningMap, hPointEval, scalarFirstLayerCharacter_apply]
  refine ⟨f, hSurj, hPointEq.trans hPoint, ?_, ?_, hDual⟩
  · intro x
    apply Prod.ext
    · exact (hDual unram x).trans (DFunLike.congr_fun hν (Additive.ofMul x))
    · exact (hDual cycl x).trans (DFunLike.congr_fun hw (Additive.ofMul x))
  · intro t x i
    let reg (j : I) : Module.Dual R M := (LinearMap.proj j).comp
      ((LinearMap.snd R R (I → R)).comp (LinearMap.snd R R (R × (I → R))))
    let c := scalarFirstLayerCharacter (Q : ℕ) r (reg i)
    let δ := quotientProj J t⁻¹
    have hModel : ρModel δ c =
        scalarFirstLayerCharacter (Q : ℕ) r (reg (i.1, i.2 * quotientProj J t)) := by
      apply ContinuousAddMonoidHom.ext
      intro y
      have hAct := sectionConjugationH1_apply (Q : ℕ) πModel sModel hsModel
        J.toSubgroup t⁻¹ c y.toMul
      rw [inv_inv] at hAct
      change (ρModel δ c) y = c (Additive.ofMul (MulAut.conjNormal (sModel t) y.toMul))
        at hAct
      refine hAct.trans ?_
      change scalarFirstLayerCharacter (Q : ℕ) r (reg i)
        (Additive.ofMul (MulAut.conjNormal (sModel t) y.toMul)) =
          scalarFirstLayerCharacter (Q : ℕ) r
            (reg (i.1, i.2 * quotientProj J t)) (Additive.ofMul y.toMul)
      rw [scalarFirstLayerCharacter_apply, scalarFirstLayerCharacter_apply]
      exact hRegular t y.toMul i
    change reg i (scalarFirstAdditiveCoordinates (Q : ℕ)
      (f (MulAut.conjNormal (sAr t) x))) =
        reg (i.1, i.2 * quotientProj J t) (scalarFirstAdditiveCoordinates (Q : ℕ) (f x))
    rw [hDual, hDual, ← hModel]
    have hAct := sectionConjugationH1_apply (Q : ℕ) πAr sAr hsAr
      J.toSubgroup t⁻¹ (e c) x
    rw [inv_inv] at hAct
    change (ρAr δ (e c)) (Additive.ofMul x) =
      (e c) (Additive.ofMul (MulAut.conjNormal (sAr t) x)) at hAct
    have heq := congrArg (fun a : HAr => a (Additive.ofMul x))
      (DFunLike.congr_fun (e.isIntertwining' δ) c)
    exact hAct.symm.trans heq.symm

open ClassFieldTower.Cohomology

omit [Finite (T₀ ⧸ J.toSubgroup)] in
/-- The actual indexed dual charts turn the supplied full cup and Bockstein
isometry into the class identities for the same central extension. The comparison
map uses the original arithmetic trace inverse and the selected model trace. -/
theorem integralFirstLayer_compare_coordinate_cup_bockstein
    [LocallyCompactSpace ΓAr] [LocallyCompactSpace ΓModel] {d : ℕ}
    (rModel : ΓModel →ₜ* Multiplicative (Fin d → R))
    (cModel : Module.Dual R (Fin d → R) ≃ₗ[R] HModel)
    (hcModel : ∀ (l : Module.Dual R (Fin d → R)) (x : ΓModel),
      cModel l (Additive.ofMul x) = l (rModel x).toAdd)
    (e : HAr ≃ₗ[R] HModel)
    (rAr : ΓAr →ₜ* Multiplicative (Fin d → R))
    (hcAr : ∀ (l : Module.Dual R (Fin d → R)) (x : ΓAr),
      e.symm (cModel l) (Additive.ofMul x) = l (rAr x).toAdd)
    (trModel : continuousCohomologyZModPLifted (Q : ℕ) ΓModel 2 →+ R)
    (trAr : continuousCohomologyZModPLifted (Q : ℕ) ΓAr 2 ≃+ R)
    (hBockstein : ∀ x : HAr, trModel (integralBockstein Q (e x)) =
      trAr (integralBockstein Q x))
    (hCup : ∀ x y : HAr, trModel (continuousH1CupClassLifted (e x) (e y)) =
      trAr (continuousH1CupClassLifted x y)) :
    let aModel (i : Fin d) : HModel :=
      h1OfCharacter
        ((characterOfH1 (finiteCoordinateCharacter (p := (Q : ℕ)) i)).comp rModel)
    let aAr (i : Fin d) : HAr :=
      h1OfCharacter
        ((characterOfH1 (finiteCoordinateCharacter (p := (Q : ℕ)) i)).comp rAr)
    let compare := trAr.symm.toAddMonoidHom.comp trModel
    (∀ i, compare (integralBockstein Q (aModel i)) = integralBockstein Q (aAr i)) ∧
      ∀ i j, compare (continuousH1CupClassLifted (aModel i) (aModel j)) =
        continuousH1CupClassLifted (aAr i) (aAr j) := by
  intro aModel aAr compare
  have hModel (i : Fin d) : aModel i = cModel (LinearMap.proj i) := by
    apply ContinuousAddMonoidHom.ext
    intro x
    change finiteCoordinateCharacter (p := (Q : ℕ)) i
      (Additive.ofMul (rModel x.toMul)) = _
    rw [finiteCoordinateCharacter_apply]
    exact (hcModel (LinearMap.proj i) x.toMul).symm
  have hAr (i : Fin d) : aAr i = e.symm (cModel (LinearMap.proj i)) := by
    apply ContinuousAddMonoidHom.ext
    intro x
    change finiteCoordinateCharacter (p := (Q : ℕ)) i
      (Additive.ofMul (rAr x.toMul)) = _
    rw [finiteCoordinateCharacter_apply]
    exact (hcAr (LinearMap.proj i) x.toMul).symm
  constructor
  · intro i
    apply trAr.injective
    change trAr (trAr.symm (trModel (integralBockstein Q (aModel i)))) = _
    rw [trAr.apply_symm_apply, hModel, hAr]
    have h := hBockstein (e.symm (cModel (LinearMap.proj i)))
    rw [e.apply_symm_apply] at h
    exact h
  · intro i j
    apply trAr.injective
    change trAr (trAr.symm (trModel (continuousH1CupClassLifted (aModel i) (aModel j)))) = _
    rw [trAr.apply_symm_apply, hModel, hModel, hAr, hAr]
    have h := hCup (e.symm (cModel (LinearMap.proj i)))
      (e.symm (cModel (LinearMap.proj j)))
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    exact h

end IntegralScalarComparison

variable (p : ℕ) [Fact p.Prime]

local notation "Gp" => Gal(SeparableClosure ℚ_[p]/ℚ_[p])
local notation "T" => TamePresentation.Carrier p
local notation "R" => ZMod p
local notation "R₂" => ZMod (p ^ 2)
local notation "Γ[" π "," J "]" => (markedPreimage π J : Subgroup Gp)
local notation "X[" h "," J "]" => (markedPreimage (tameProjection p h) J : Subgroup (Carrier p h))

local instance : IsTopologicalGroup Gp :=
  inferInstanceAs (IsTopologicalGroup
    (InfiniteGalois.profiniteGalGrp ℚ_[p] (SeparableClosure ℚ_[p])))

/-- The marked degree-one comparison dualizes to the prescribed arithmetic quotient.
The scalar coordinates come from the unramified and evaluation-dual characters.
Equivariance of the comparison gives regular translation on wild inertia. -/
theorem exists_padic_scalarFirstLayerMatches_of_h1Equiv
    (π : Gp →ₜ* T) (s : T →ₜ* Gp) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) (a : J.toSubgroup) (h : ℤ_[p]ˣ)
    (z : ContinuousH1ZMod (p := p ^ 2) (G := Γ[π,J]))
    (ν : ContinuousH1ZMod (p := p) (G := Γ[π,J]))
    (hνWild : ∀ x : π.toMonoidHom.ker, ν (Additive.ofMul (wildInMarked p π J x)) = 0)
    {S : Type*} [Group S] (q : S →* T ⧸ J.toSubgroup) (β : (T ⧸ J.toSubgroup) →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (hSurjΦ : Function.Surjective Φ)
    (hΦ : ∀ x, scalarRegularTargetProjection p q β (Φ x) = quotientProj J (tameProjection p h x))
    (η : T →* S) (hη : ∀ t, q (η t) = quotientProj J t)
    (hΦSec : ∀ t, Φ (tameSection p h t) = SemidirectProduct.inr (η t))
    (heC : (eC (Multiplicative.ofAdd 1)).1 = η a.1)
    (e : ContinuousH1ZMod (p := p) (G := X[h,J]) ≃ₗ[R] ContinuousH1ZMod (p := p) (G := Γ[π,J])) :
    let Δ := T ⧸ J.toSubgroup
    letI : Finite Δ := quotientFinite J
    let aJ := markedTameSectionRestriction p π s hs J a
    let aX : X[h,J] := ⟨tameSection p h a.1, by
      change tameProjection p h (tameSection p h a.1) ∈ J.toSubgroup
      rw [show tameProjection p h (tameSection p h a.1) = a.1 from
        DFunLike.congr_fun (tameProjection_comp_tameSection p h) a.1]
      exact a.2⟩
    let r := markedScalarFirstMap p h J q β eC Φ hΦ
    let unram : Module.Dual R (R × (R × (Δ → R))) := LinearMap.fst R R (R × (Δ → R))
    let cycl := (LinearMap.fst R R (Δ → R)).comp (LinearMap.snd R R (R × (Δ → R)))
    let ρX := sectionConjugationH1 p (tameProjection p h) (tameSection p h)
      (tameProjection_comp_tameSection p h) J.toSubgroup
    let ρΓ := sectionConjugationH1 p π s hs J.toSubgroup
    (∀ c, e c (Additive.ofMul aJ) = c (Additive.ofMul aX)) →
    e (scalarFirstLayerCharacter p r unram) = ν →
    e (scalarFirstLayerCharacter p r cycl) =
      reduceZModCharacter (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) z →
    (∀ δ c, e (ρX δ c) = ρΓ δ (e c)) →
    ∃ f : Γ[π,J] →ₜ* ScalarFirstCoordinates p Δ,
      ScalarFirstLayerMatches p π s hs J a z f ∧
      ∀ (l : Module.Dual R (R × (R × (Δ → R)))) (x : Γ[π,J]),
        l (scalarFirstAdditiveCoordinates p (f x)) =
          e (scalarFirstLayerCharacter p r l) (Additive.ofMul x) := by
  intro Δ aJ aX r unram cycl ρX ρΓ hPointEval hν hz hEquiv
  let : Finite Δ := quotientFinite J
  let M := R × (R × (Δ → R))
  let : Module.Finite R M := Module.Finite.of_finite
  have hr : Function.Surjective r := markedScalarFirstMap_surjective p h J q β eC Φ hΦ hSurjΦ
  have hPoint : r aX = (Multiplicative.ofAdd 1, 1) :=
    markedScalarFirstMap_frobenius p h J q β eC Φ η hΦ hΦSec a heC
  have hReg := markedScalarFirstMap_regular_conj p h J q β eC Φ η hΦ hΦSec hη
  obtain ⟨f, hSurj, hDual⟩ := exists_scalarFirstLayer_dualMap p r hr e
  have hPointEq : f aJ = r aX := by
    change scalarFirstAdditiveCoordinates p (f aJ) = scalarFirstAdditiveCoordinates p (r aX)
    apply (Module.evalEquiv R M).injective
    ext l
    change l (scalarFirstAdditiveCoordinates p (f aJ)) =
      l (scalarFirstAdditiveCoordinates p (r aX))
    rw [hDual, hPointEval, scalarFirstLayerCharacter_apply]
  refine ⟨f, ⟨hSurj, hPointEq.trans hPoint, ?_, ?_⟩, hDual⟩
  · intro x
    let y := wildInMarked p π J x
    refine ⟨Multiplicative.toAdd.injective ((hDual unram y).trans ?_), (hDual cycl y).trans ?_⟩
    · rw [hν]
      exact hνWild x
    · rw [hz]
      rfl
  · intro t x i
    let reg (k : Δ) : Module.Dual R M := (LinearMap.proj k).comp
      ((LinearMap.snd R R (Δ → R)).comp (LinearMap.snd R R (R × (Δ → R))))
    let c := scalarFirstLayerCharacter p r (reg i)
    let δ := quotientProj J t⁻¹
    have hδ : δ = QuotientGroup.mk' J.toSubgroup t⁻¹ := quotientProj_apply J t⁻¹
    have hModel : ρX δ c = scalarFirstLayerCharacter p r (reg (i * quotientProj J t)) := by
      apply ContinuousAddMonoidHom.ext
      intro y
      let yX : X[h,J] := y.toMul
      have hAct : (ρX δ c) y =
          c (Additive.ofMul (MulAut.conjNormal (tameSection p h t) yX)) := by
        have hh := sectionConjugationH1_apply p (tameProjection p h)
          (tameSection p h) (tameProjection_comp_tameSection p h) J.toSubgroup t⁻¹ c y.toMul
        rw [inv_inv] at hh
        rw [hδ]
        exact hh
      refine hAct.trans ?_
      dsimp only [c]
      change scalarFirstLayerCharacter p r (reg i)
        (Additive.ofMul (MulAut.conjNormal (tameSection p h t) yX)) =
          scalarFirstLayerCharacter p r (reg (i * quotientProj J t)) (Additive.ofMul yX)
      rw [scalarFirstLayerCharacter_apply, scalarFirstLayerCharacter_apply]
      exact hReg t yX i
    let y := wildInMarked p π J x
    have hConj : wildInMarked p π J (MulAut.conjNormal (s t) x) =
        MulAut.conjNormal (s t) y := rfl
    change reg i (scalarFirstAdditiveCoordinates p (f (wildInMarked p π J
      (MulAut.conjNormal (s t) x)))) =
      reg (i * quotientProj J t) (scalarFirstAdditiveCoordinates p (f y))
    rw [hConj, hDual, hDual, ← hModel]
    have hAct : (ρΓ δ (e c)) (Additive.ofMul y) =
        (e c) (Additive.ofMul (MulAut.conjNormal (s t) y)) := by
      have hh := sectionConjugationH1_apply p π s hs J.toSubgroup t⁻¹ (e c) y
      rw [inv_inv] at hh
      rw [hδ]
      exact hh
    have heq := congrArg (fun a : ContinuousH1ZMod (p := p) (G := Γ[π,J]) =>
      a (Additive.ofMul y)) (hEquiv δ c)
    exact hAct.symm.trans heq.symm

end JannsenWingberg.Arithmetic
