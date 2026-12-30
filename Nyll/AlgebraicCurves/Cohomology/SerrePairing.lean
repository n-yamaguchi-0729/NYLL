/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections

public import Nyll.AlgebraicCurves.Cohomology.MemAdeleSpaceIffMemRepartitions
import Nyll.AlgebraicCurves.Cohomology.MemPrincipalRepartitionsIffCoeMemGlobalSub
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.WeilOfKaehlerMemOmegaSpace

/-! # Serre duality on representatives

Sum the local linear forms against each adelic family. On regular forms
the resulting map factors through the first cohomology quotient. Each
two-chart pairing is the pullback of that same linear map.
-/

@[expose] public noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasCanonicalLocalResidueKStar K F]

/-- Sum of residues outside the chart. -/
def residueSumOffChart (S₀ : Set (Place K F)) (ω : Ω[F⁄K]) (f : F) : K :=
  ∑ᶠ v, kaehlerResidueTerm ω (extendOffChart K S₀ f).val v

theorem residueSumOffChart_def (S₀ : Set (Place K F)) (ω : Ω[F⁄K]) (f : F) :
    residueSumOffChart S₀ ω f = ∑ᶠ v, kaehlerResidueTerm ω (extendOffChart K S₀ f).val v := rfl

open Classical in
theorem kaehlerResidueTerm_extendOffChart (S₀ : Set (Place K F)) (ω : Ω[F⁄K]) (f : F)
    (v : Place K F) :
    kaehlerResidueTerm ω (extendOffChart K S₀ f).val v =
      if v ∈ S₀ then 0 else kaehlerResidueTerm ω (diagonalHom K F f) v := by
  let L := (HasCanonicalLocalResidueKStar.dataKStar v).toLocalResidueData.pairing ω
  change L ((extendOffChart K S₀ f).val v) = _
  by_cases i : v ∈ S₀
  · rw [coe_extendOffChart_apply_of_mem f i, ite_eq_left i]
    exact map_zero L
  rw [ite_eq_right i]
  exact congrArg L (coe_extendOffChart_apply_of_not_mem f i)

variable [∀ v : Place K F, v.DCoordGenerates] [Nontrivial Ω[F⁄K]]

/-- The local form defined by the residue. -/
def localResidueForm (v : Place K F) (x : F) : Module.Dual K Ω[F⁄K] :=
  (Algebra.trace K v.ResidueField) ∘ₗ v.localResidue ∘ₗ LinearMap.mulLeft K x ∘ₗ
    v.parameterEquiv.symm.toLinearMap.restrictScalars K

theorem kaehlerResidueTerm_zero_left (α : Place K F → F) (v : Place K F) :
    kaehlerResidueTerm (0 : Ω[F⁄K]) α v = 0 :=
  map_zero (localResidueForm v (α v))

variable [HasCanonicalDivisor (K := K) (F := F)]

theorem residueSupport_finite (a : adeleSpace K F) (ω : Ω[F⁄K]) :
    (Function.support (kaehlerResidueTerm ω a.val)).Finite := by
  by_cases nz : ω ≠ 0
  · exact kaehlerResidueTerm_support_finite_of_adeleSpace nz a.property
  rw [not_ne_iff.mp nz]
  exact Set.finite_empty.subset fun v hv => (hv (kaehlerResidueTerm_zero_left a.val v)).elim

/-- Residues of an adele. -/
def adeleResidues (a : adeleSpace K F) : Module.Dual K Ω[F⁄K] :=
  sumPointwiseFinite (fun v => localResidueForm v (a.val v)) (residueSupport_finite a)

variable [HasPrincipalDivisors K F]

/-- The adele associated to the local data. -/
def asAdele (a : repartitions K F) : adeleSpace K F :=
  ⟨a.val, mem_adeleSpace_iff_mem_repartitions.mpr a.property⟩

omit [HasCanonicalLocalResidueKStar K F]
    [∀ (v : Place K F), v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]]
    [HasCanonicalDivisor (K := K) (F := F)] in
theorem coe_extendOffChart_mem_adeleSpace (S₀ : Set (Place K F)) (f : F) :
    (extendOffChart K S₀ f).val ∈ adeleSpace K F := (asAdele (extendOffChart K S₀ f)).property

variable (K F) in
/-- The action through residues. -/
def residueAction : repartitions K F →ₗ[K] Module.Dual K (regularDifferentials K F) where
  toFun a := (adeleResidues (asAdele a)).comp (regularDifferentials K F).subtype
  map_add' a b := by
    refine LinearMap.ext fun ω => ?_
    by_cases nz : ω.val ≠ 0
    · exact map_add (weilOfKaehler K F nz) (asAdele a) (asAdele b)
    simp only [show ω = 0 from Subtype.ext (not_ne_iff.mp nz), map_zero]
  map_smul' c a := by
    refine LinearMap.ext fun ω => ?_
    by_cases nz : ω.val ≠ 0
    · exact map_smul (weilOfKaehler K F nz) c (asAdele a)
    simp only [show ω = 0 from Subtype.ext (not_ne_iff.mp nz), map_zero]

theorem residueAction_kills_relations (hRT : ResidueTheorem K F) :
    repartitionsOf (0 : Divisor K F) ⊔ principalRepartitions K F ≤
      LinearMap.ker (residueAction K F) := by
  intro a ha
  rw [LinearMap.mem_ker]
  refine LinearMap.ext fun ω => ?_
  by_cases nz : ω.val ≠ 0
  · have positive : 0 ≤ canonicalDivisorOf nz := by
      intro v
      obtain ⟨f, hf, e⟩ := ω.property v
      rw [canonicalDivisorOf_apply]
      change 0 ≤ v.ord (v.differentialCoeff ω.val)
      rw [v.differentialCoeff_unique e]
      exact v.ord_nonneg_of_mem hf
    have mem := omegaSpace_antitone positive (weilOfKaehler_mem_omegaSpace_of_residueTheorem hRT nz)
    change weilOfKaehler K F nz (asAdele a) = 0
    apply (Submodule.mem_dualAnnihilator _).mp mem (asAdele a)
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp ha
    exact Submodule.mem_sup.mpr ⟨asAdele b, hb, asAdele c,
      mem_principalRepartitions_iff_coe_mem_globalSub.mp hc, rfl⟩
  simp only [show ω = 0 from Subtype.ext (not_ne_iff.mp nz), map_zero]

/-- The adelic Serre pairing. -/
def serreAdelicPairing (hRT : ResidueTheorem K F) :
    regularDifferentials K F →ₗ[K] Module.Dual K (H1 (0 : Divisor K F)) :=
  (Submodule.liftQ _ _ (residueAction_kills_relations hRT)).flip

theorem serreAdelicPairing_mk (hRT : ResidueTheorem K F) (ω : regularDifferentials K F)
    (nz : ω.val ≠ 0) (a : repartitions K F) :
    serreAdelicPairing hRT ω (Submodule.Quotient.mk a) =
      weilOfKaehler K F nz (asAdele a) := rfl

/-- The Serre pairing on cohomology. -/
def serrePairing (hRT : ResidueTheorem K F) {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ =
  Set.univ) :
    regularDifferentials K F →ₗ[K] Module.Dual K (cechH1 S₀ S₁ (0 : Divisor K F)) :=
  (cechH1ToH1 hcover 0).dualMap ∘ₗ serreAdelicPairing hRT

@[simp] theorem serrePairing_apply_mk (hRT : ResidueTheorem K F) {S₀ S₁ : Set (Place K F)}
    (hcover : S₀ ∪ S₁ = Set.univ) (ω : regularDifferentials K F)
    (f : lSpaceOn (S₀ ∩ S₁) (0 : Divisor K F)) :
    serrePairing hRT hcover ω (Submodule.Quotient.mk f) = residueSumOffChart S₀ ω f := rfl

open Classical in
theorem serrePairing_apply_mk_eq_finsum_ite (hRT : ResidueTheorem K F) {S₀ S₁ : Set (Place K F)}
    (hcover : S₀ ∪ S₁ = Set.univ) (ω : regularDifferentials K F)
    (f : lSpaceOn (S₀ ∩ S₁) (0 : Divisor K F)) :
    serrePairing hRT hcover ω (Submodule.Quotient.mk f) =
      ∑ᶠ v, if v ∈ S₀ then 0 else kaehlerResidueTerm ω (diagonalHom K F f) v :=
  finsum_congr (kaehlerResidueTerm_extendOffChart S₀ ω f)

end AlgebraicCurve
