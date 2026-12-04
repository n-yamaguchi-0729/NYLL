/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.ArithmeticTame
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicClosureDegree
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationResidueExactness
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationAbsoluteResidueGroup
public import Nyll.EtaleFundamentalGroups.Inertia.OriginalNormalizationResidueCoefficient
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.KrullTopology

/-!
# The unramified degree of the actual p-adic Galois group

The residue action on the literal normalization quotient is continuous in the Krull topology.
For a finite residue subextension, lifts of its finitely many elements lie in one finite
extension of the original field. Its open fixing subgroup maps into the residue fixing subgroup.
-/

public section

noncomputable section

namespace JannsenWingberg.ArithmeticTame

open CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia
open scoped Topology

variable (p : ℕ) [Fact p.Prime]

local notation "K" => ℚ_[p]
local notation "Ω" => SeparableClosure ℚ_[p]
local notation "A" => ℤ_[p]
local notation "B" => CommAlgCat.carrier (normalizationCommAlgCat A Ω)
local notation "G" => Gal(Ω/K)
local notation "κ" => IsLocalRing.ResidueField A

variable (Qp : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier)
  [Qp.IsMaximal]

local notation "E" => normalizationResidueFieldObject A Ω Qp

/-- The canonical algebra on the literal normalization residue field. -/
abbrev padicResidueFieldAlgebra : Algebra κ (E).α :=
  normalizationResidueFieldAlgebra A Ω Qp

attribute [local instance] padicResidueFieldAlgebra

private def residueAction : G →* Gal((E).α/κ) :=
  (eqToIso (normalizationResidueAutomorphisms_eq_fieldObject A Ω Qp)).hom.hom'.comp
    ((normalizationResidueMorphism A K Ω Qp).hom'.comp
      (padicDecompositionEquiv p Qp).symm.toMonoidHom)

private theorem residueAction_mk (g : G) (b : B) :
    residueAction p Qp g (Ideal.Quotient.mk Qp b) =
      Ideal.Quotient.mk Qp (normalizationGaloisRingHom A K Ω g b) := by
  let d := (padicDecompositionEquiv p Qp).symm g
  let φ := (normalizationResidueMorphism A K Ω Qp).hom' d
  have h₁ := normalizationResidueAutomorphisms_fieldObject_apply A Ω Qp φ
    ((Ideal.Quotient.mk Qp) b)
  change residueAction p Qp g (Ideal.Quotient.mk Qp b) =
    normalizationResidueActionScalar A Ω Qp φ (Ideal.Quotient.mk Qp b) at h₁
  have h₂ := DFunLike.congr_fun
    (originalNormalizationResidueMorphism_coefficientMap A K Ω Qp d) b
  change normalizationResidueActionScalar A Ω Qp φ (Ideal.Quotient.mk Qp b) =
    Ideal.Quotient.mk Qp (normalizationGaloisRingHom A K Ω
      ((padicDecompositionEquiv p Qp) d) b) at h₂
  rw [MulEquiv.apply_symm_apply] at h₂
  exact h₁.trans h₂

private theorem residueAction_continuous : Continuous (residueAction p Qp) := by
  apply continuous_of_tendsto_nhds_one (residueAction p Qp)
  intro S hS
  obtain ⟨J, finiteJ, hJ⟩ := (krullTopology_mem_nhds_one_iff κ (E).α S).1 hS
  let : FiniteDimensional κ J := finiteJ
  let : Finite κ := Finite.of_equiv (ZMod p) PadicInt.residueField.toEquiv.symm
  let : Finite J := Module.finite_of_finite κ
  choose b hb using fun x : J => Ideal.Quotient.mk_surjective (I := Qp) x.1
  let j := normalizationAmbientRingHom A (CommAlgCat.of A Ω)
  let s : Set Ω := Set.range (fun x : J => j (b x))
  have : Finite s := (Set.finite_range _).to_subtype
  let L := IntermediateField.adjoin K s
  have hfinite : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  apply (krullTopology_mem_nhds_one_iff K Ω _).2
  refine ⟨L, hfinite, ?_⟩
  intro g hg
  apply hJ
  apply (IntermediateField.mem_fixingSubgroup_iff J (residueAction p Qp g)).2
  intro x hx
  let xJ : J := ⟨x, hx⟩
  have hfix : g (j (b xJ)) = j (b xJ) :=
    (IntermediateField.mem_fixingSubgroup_iff L g).1 hg _
      (IntermediateField.subset_adjoin K s ⟨xJ, rfl⟩)
  have hbfix : normalizationGaloisRingHom A K Ω g (b xJ) = b xJ := by
    have hj : Function.Injective j := Subtype.val_injective
    apply hj
    have h := DFunLike.congr_fun (normalizationGaloisRingHom_commutes A K Ω g) (b xJ)
    exact h.trans hfix
  calc
    residueAction p Qp g x = residueAction p Qp g (Ideal.Quotient.mk Qp (b xJ)) :=
      congrArg (residueAction p Qp g) (hb xJ).symm
    _ = x := by rw [residueAction_mk, hbfix, hb xJ]

/-- The actual p-adic residue action as a map of Krull topological groups. -/
def padicResidueAction : G →ₜ* Gal((E).α/κ) where
  toMonoidHom := residueAction p Qp
  continuous_toFun := residueAction_continuous p Qp

/-- The actual residue action evaluates using the original quotient-field action. -/
theorem padicResidueAction_of_decomposition
    (d : (normalizationDecompositionGroup A K Ω Qp).carrier) (z : (E).α) :
    padicResidueAction p Qp (padicDecompositionEquiv p Qp d) z =
      actualNormalizationQuotientActionScalar A K Ω Qp d z := by
  let e := eqToIso (normalizationResidueAutomorphisms_eq_fieldObject A Ω Qp)
  let q := (normalizationResidueMorphism A K Ω Qp).hom'
  change nativeFieldResidueActionScalar κ E (padicResidueFieldAlgebra p Qp)
    (e.hom.hom' (q ((padicDecompositionEquiv p Qp).symm (padicDecompositionEquiv p Qp d)))) z = _
  rw [MulEquiv.symm_apply_apply]
  exact normalizationResidueAutomorphisms_fieldObject_apply A Ω Qp (q d) z

/-- The kernel of the actual residue action is the original inertia group. -/
private theorem padicResidueAction_ker :
    (padicResidueAction p Qp).toMonoidHom.ker = (padicInertiaInclusion p Qp).toMonoidHom.range := by
  let e := eqToIso (normalizationResidueAutomorphisms_eq_fieldObject A Ω Qp)
  let j := actualNormalizationInertiaToDecomposition A K Ω Qp
  let d := padicDecompositionEquiv p Qp
  let r := (normalizationResidueMorphism A K Ω Qp).hom'
  apply Subgroup.ext
  intro g
  have h : r (d.symm g) = 1 ↔ g ∈ (padicInertiaInclusion p Qp).toMonoidHom.range := by
    change d.symm g ∈ r.ker ↔ g ∈ _
    rw [actualNormalizationResidueMorphism_ker]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (congrArg d hi).trans (d.apply_symm_apply g)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (d.symm_apply_apply (j i)).symm⟩
  have hi : Function.Injective e.hom.hom' := by
    intro x y he
    exact ((GrpCat.inv_hom_apply e x).symm.trans (congrArg e.inv he)).trans
      (GrpCat.inv_hom_apply e y)
  change e.hom.hom' (r (d.symm g)) = 1 ↔ _
  exact (map_eq_one_iff e.hom.hom' hi).trans h

private def absoluteDegree : G →ₜ* ClassFormation.ZHatMul := by
  let : Fintype κ := Fintype.ofEquiv (ZMod p) PadicInt.residueField.toEquiv.symm
  have : IsAlgClosed (E).α := normalizationAbsoluteResidue_isAlgClosed A K Ω Qp
  have : Algebra.IsAlgebraic κ (E).α := normalizationResidueFieldAlgebra_isAlgebraic A Ω Qp
  exact (LocalClassFieldTheory.residueAbsoluteDegreeIn κ (E).α).comp (padicResidueAction p Qp)

private theorem absoluteDegree_ker :
    (absoluteDegree p Qp).toMonoidHom.ker = (padicInertiaInclusion p Qp).toMonoidHom.range := by
  let : Fintype κ := Fintype.ofEquiv (ZMod p) PadicInt.residueField.toEquiv.symm
  have : IsAlgClosed (E).α := normalizationAbsoluteResidue_isAlgClosed A K Ω Qp
  have : Algebra.IsAlgebraic κ (E).α := normalizationResidueFieldAlgebra_isAlgebraic A Ω Qp
  rw [← padicResidueAction_ker]
  let d := LocalClassFieldTheory.residueAbsoluteDegreeIn κ (E).α
  change (d.toMonoidHom.comp (padicResidueAction p Qp).toMonoidHom).ker = _
  exact MonoidHom.ker_comp_of_injective _ _
    (LocalClassFieldTheory.residueAbsoluteFrobeniusEquivIn κ (E).α).symm.injective

/-- The unramified degree on the actual p-adic tame Galois quotient. -/
def padicTameDegree : PadicTameQuotient p Qp →ₜ* ClassFormation.ZHatMul :=
  ProCGroups.QuotientGroup.liftₜ (padicWildSubgroup p Qp) (absoluteDegree p Qp) (by
    rw [absoluteDegree_ker, padicWildSubgroup, Subgroup.map_map]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩)

/-- A lift acting by arithmetic Frobenius has unramified degree `1`. -/
theorem padicTameDegree_of_residueFrobenius (g : G)
    (h : ∀ z : (E).α, padicResidueAction p Qp g z = z ^ p) :
    padicTameDegree p Qp (padicTameProjection p Qp g) =
      Multiplicative.ofAdd (1 : ClassFormation.ZHat) := by
  let : Fintype κ := Fintype.ofEquiv (ZMod p) PadicInt.residueField.toEquiv.symm
  have hc : Fintype.card κ = p :=
    (Fintype.card_congr PadicInt.residueField.toEquiv).trans (ZMod.card p)
  have : IsAlgClosed (E).α := normalizationAbsoluteResidue_isAlgClosed A K Ω Qp
  have : Algebra.IsAlgebraic κ (E).α := normalizationResidueFieldAlgebra_isAlgebraic A Ω Qp
  change LocalClassFieldTheory.residueAbsoluteDegreeIn κ (E).α (padicResidueAction p Qp g) = _
  have heq : padicResidueAction p Qp g = FiniteField.frobeniusAlgEquivOfAlgebraic κ (E).α := by
    apply AlgEquiv.ext
    intro z
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hc]
    exact h z
  rw [heq]
  exact LocalClassFieldTheory.residueAbsoluteDegreeIn_frobenius κ (E).α

/-- A tame quotient element has trivial degree exactly when it belongs to tame inertia. -/
theorem padicTameDegree_ker :
    (padicTameDegree p Qp).toMonoidHom.ker = (padicTameInertia p Qp).toMonoidHom.range := by
  apply Subgroup.ext
  intro z
  obtain ⟨g, rfl⟩ := padicTameProjection_surjective p Qp z
  change absoluteDegree p Qp g = 1 ↔ _
  have h : absoluteDegree p Qp g = 1 ↔ g ∈ (padicInertiaInclusion p Qp).toMonoidHom.range := by
    change g ∈ (absoluteDegree p Qp).toMonoidHom.ker ↔ _
    rw [absoluteDegree_ker]
  rw [h]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(actualTameQuotientProjection A K Ω Qp).hom' x, padicTameInertia_projection p Qp x⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := actualTameQuotientProjection_surjective A K Ω Qp y
    change padicTameInertia p Qp ((actualTameQuotientProjection A K Ω Qp).hom' x) =
      padicTameProjection p Qp g at hy
    rw [padicTameInertia_projection] at hy
    have hd : absoluteDegree p Qp (padicInertiaInclusion p Qp x) = absoluteDegree p Qp g :=
      congrArg (padicTameDegree p Qp) hy
    have hx : absoluteDegree p Qp (padicInertiaInclusion p Qp x) = 1 := by
      change padicInertiaInclusion p Qp x ∈ (absoluteDegree p Qp).toMonoidHom.ker
      rw [absoluteDegree_ker]
      exact ⟨x, rfl⟩
    exact h.mp (hd.symm.trans hx)

end JannsenWingberg.ArithmeticTame
