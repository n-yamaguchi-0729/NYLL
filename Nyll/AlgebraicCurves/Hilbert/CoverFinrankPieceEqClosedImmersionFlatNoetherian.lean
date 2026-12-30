/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.ChartSectionsBaseChange
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Hilbert.SmallFieldModel
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceLinearEquivTwistObj
public import Nyll.SchemeTheory.ProjectiveSpace.StandardChartsBaseChange
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceSubsingletonHSuccTwist
public import Nyll.AlgebraicCurves.Hilbert.IdealMemIffAppAwayToSectionEqZeroPolynomial
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceFiniteProjectiveH0Twist
public import Nyll.SchemeTheory.ProjectiveSpace.BaseChange
public import Nyll.SchemeTheory.RingTheory.Flat.ModuleFlatFlatKerBijectiveKerBaseChangeHom
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceH0TwistHomogeneousValEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.ProjSpaceLinearEquivBaseChangeCochainTwist
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceLinearMapHomogeneousSubmoduleTwistObjTopValEq
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.ProjSpaceFlatCochainTwistSubsingletonCochain
public import Nyll.AlgebraicCurves.Hilbert.FinrankPieceEqEvalClosedImmersion

/-! # Principal opens carrying a single Hilbert polynomial

In each large degree the rank of the module of global sections is locally
constant. Noetherianity makes these infinitely many local constraints
simultaneously open. On each resulting open one geometric fibre therefore
determines every sufficiently large value, including its polynomial.
-/

@[expose] public section

namespace AlgebraicGeometry.HilbertFunctor

open CategoryTheory CategoryTheory.Limits MvPolynomial ProjSpace
open AlgebraicCurves.Hilbert.Proofs.HilbertPolynomialRanks.GotzReg

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {n : ℕ} {A : Type u} [CommRing A] {Z : Scheme.{u}}
  (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) A))

/-- A single polynomial governs the geometric fibres above a principal open. -/
abbrev RanksOn (a : A) (P : Polynomial ℚ) (D : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra A k], IsUnit (algebraMap A k a) →
    ∀ (Y : Scheme.{u}) (j : Y ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k)) (e : Y ⟶ Z),
      IsClosedImmersion j →
      IsPullback e (j ≫ ProjSpace.π k n) (ι ≫ ProjSpace.π A n)
        (Spec.map (CommRingCat.ofHom (algebraMap A k))) →
      e ≫ ι = j ≫ ProjSpace.map A k n →
      ∀ I : Ideal (MvPolynomial (Fin (n + 1)) k),
        (∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) → ChartCriterion j I →
        ∀ d ≥ D, (Module.finrank k (piece I d) : ℚ) = P.eval (d : ℚ)

/-- The rank condition on a covering family. -/
abbrev RankCover : Prop :=
  ∃ (J : Type) (_ : Fintype J) (r : J → A), Ideal.span (Set.range r) = ⊤ ∧
    ∀ j, ∃ (P : Polynomial ℚ) (_ : IsHilbPoly n P) (D : ℕ), RanksOn ι (r j) P D


variable [IsNoetherianRing A]

private theorem commonNeighborhood (v : ℕ → PrimeSpectrum A → ℕ)
    (lc : ∀ i, IsLocallyConstant (v i)) (p : PrimeSpectrum A) :
    ∃ a : A, p ∈ PrimeSpectrum.basicOpen a ∧
      ∀ q ∈ PrimeSpectrum.basicOpen a, ∀ i, v i q = v i p := by
  let U (i : ℕ) := v i ⁻¹' {v i p}
  obtain ⟨s, hs⟩ := (TopologicalSpace.NoetherianSpace.isCompact
    (⋃ i, (U i)ᶜ)).elim_finite_subcover
    (fun i => (U i)ᶜ) (fun i => ((lc i).isClopen_fiber (v i p)).isClosed.isOpen_compl)
    Set.Subset.rfl
  have neighborhood : IsOpen (⋂ i ∈ s, U i) :=
    isOpen_biInter_finset fun i _ => ((lc i).isClopen_fiber (v i p)).isOpen
  obtain ⟨_, ⟨a, rfl⟩, inside, sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show p ∈ ⋂ i ∈ s, U i from Set.mem_iInter₂.mpr fun _ _ => rfl) neighborhood
  refine ⟨a, inside, fun q hq i => ?_⟩
  by_contra ne
  obtain ⟨j, hj, outside⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_iUnion.mpr ⟨i, ne⟩))
  exact outside (Set.mem_iInter₂.mp (sub hq) j hj)

private noncomputable def twistRank [IsClosedImmersion ι] (d : ℕ) : PrimeSpectrum A → ℕ :=
  Module.rankAtStalk ↥((twist (ι ≫ ProjSpace.π A n) ι d).H0 (stdCoverPullback ι))

private noncomputable def fibrePoint
  (A k : Type u) [CommRing A] [Field k] [Algebra A k] : PrimeSpectrum A :=
  ⟨RingHom.ker (algebraMap A k), RingHom.ker_isPrime _⟩

private theorem largeRanks [IsClosedImmersion ι] (flat : Flat (ι ≫ ProjSpace.π A n)) :
    ∃ D : ℕ, ∀ d ≥ D, IsLocallyConstant (twistRank ι d) ∧
      ∀ (k : Type u) [Field k] [Algebra A k] (Y : Scheme.{u})
        (j : Y ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion j] (e : Y ⟶ Z),
        IsPullback e (j ≫ ProjSpace.π k n) (ι ≫ ProjSpace.π A n)
          (Spec.map (CommRingCat.ofHom (algebraMap A k))) →
        e ≫ ι = j ≫ ProjSpace.map A k n →
        ∀ I : Ideal (MvPolynomial (Fin (n + 1)) k), ChartCriterion j I →
        Module.finrank k (piece I d) = twistRank ι d (fibrePoint A k) := by
  classical
  obtain ⟨b, vanish⟩ := exists_forall_subsingleton_HSucc_twist ι (ι ≫ ProjSpace.π A n) rfl
  obtain ⟨c, generate⟩ :=
    exists_forall_H0_twist_exists_isHomogeneous_forall_val_eq_of_isClosedImmersion ι
  refine ⟨max b c, fun d hd => ?_⟩
  let L := twist (ι ≫ ProjSpace.π A n) ι d
  let U := stdCoverPullback ι
  obtain ⟨flatC, bound⟩ := flat_cochain_twist_and_subsingleton_cochain_of_flat ι flat d
  have exactC (i : ℕ) : LinearMap.ker (L.d U (i + 1)) ≤ LinearMap.range (L.d U i) := by
    intro x hx
    have : Subsingleton (L.HSucc U i) := vanish d (le_of_max_le_left hd) i
    exact (Submodule.Quotient.mk_eq_zero (LinearCech.boundaries (L.d U) i)).mp
      (show (Submodule.Quotient.mk ⟨x, hx⟩ : L.HSucc U i) = 0 from Subsingleton.elim _ _)
  obtain ⟨flatH, comparison, _⟩ :=
    Module.Flat.flat_ker_and_bijective_kerBaseChangeHom_of_forall_ker_le_range
      (L.cochain U) (L.d U) (L.d_comp_d U) (n + 1) bound exactC
  obtain ⟨sections, values, _⟩ := exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq ι d
  obtain ⟨ev, onChart⟩ :=
    HomogeneousSectionsH0.exists_theta_of_section_map ι d sections values
  have surj : Function.Surjective ev := by
    rintro ⟨x, hx⟩
    obtain ⟨p, deg, rep⟩ := generate d (le_of_max_le_right hd) x hx
    refine ⟨⟨p, deg⟩, Subtype.ext (funext fun s => twistObj.ext (funext fun i => ?_))⟩
    exact (onChart ⟨p, deg⟩ s i).trans (rep s i).symm
  have : Module.Finite A ↥(L.H0 U) := Module.Finite.of_surjective ev surj
  have : Module.Flat A ↥(L.H0 U) := flatH
  have : Module.FinitePresentation A ↥(L.H0 U) := Module.finitePresentation_of_finite A _
  refine ⟨Module.isLocallyConstant_rankAtStalk, ?_⟩
  intro k _ _ Y j _ e square comm I charts
  let q : PrimeSpectrum k := ⟨⊥, inferInstance⟩
  let iso := LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom (L.d U 0) k) (comparison k)
  let M := LinearMap.ker ((L.d U 0).baseChange k)
  have fin : Module.Finite k ↥M := Module.Finite.equiv iso
  have rank (r : PrimeSpectrum k) : Module.rankAtStalk ↥M r = twistRank ι d (fibrePoint A k) := by
    rw [Subsingleton.elim r q, ← Module.rankAtStalk_eq_of_equiv iso,
      Module.rankAtStalk_baseChange]
    rfl
  let forms := (L.H0 U).subtype ∘ₗ ev
  have spans : M ≤ LinearMap.range (forms.baseChange k) := by
    intro x hx
    obtain ⟨w, hw⟩ := (comparison k).2 ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := LinearMap.baseChange_surjective k surj w
    refine ⟨p, ?_⟩
    rw [show forms = (L.H0 U).subtype ∘ₗ ev from rfl, LinearMap.baseChange_comp]
    exact congrArg Subtype.val hw
  have proj : Module.Projective k ↥M :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace k ↥M)
  obtain ⟨_, _, count, represent⟩ :=
    finite_projective_H0_twist_of_ker_baseChange_of_isPullback ι k j e square comm d forms
      (fun p deg => onChart ⟨p, deg⟩) _ fin proj rank spans
  obtain ⟨θ, coeff, _⟩ := exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq j d
  obtain ⟨φ, formula⟩ := HomogeneousSectionsH0.exists_theta_of_section_map j d θ coeff
  have equations : relations I d = LinearMap.ker φ := by
    refine Submodule.ext fun x => ?_
    rw [LinearMap.mem_ker, HomogeneousSectionsH0.theta_eq_zero_iff φ formula]
    exact charts d x.val x.property
  have onto : Function.Surjective φ := by
    intro x
    obtain ⟨p, deg, image⟩ := represent x.val x.property
    refine ⟨⟨p, deg⟩, Subtype.ext (funext fun s => twistObj.ext (funext fun i => ?_))⟩
    exact (formula ⟨p, deg⟩ s i).trans (image s i).symm
  have dim := count q
  rw [Module.rankAtStalk_eq_finrank_of_free] at dim
  exact ((Submodule.quotEquivOfEq _ _ equations).trans
    (φ.quotKerEquivOfSurjective onto)).finrank_eq.trans dim

theorem exists_cover_forall_finrank_piece_eq_of_isClosedImmersion_of_flat_of_isNoetherianRing
    (n : ℕ) (A : Type u) [CommRing A] [IsNoetherianRing A]
    (Z : Scheme.{u}) (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) A))
    (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ ProjSpace.π A n)) : RankCover ι := by
  classical
  obtain ⟨D, ranks⟩ := largeRanks ι hfl
  choose a inside same using commonNeighborhood (A := A) (fun i => twistRank ι (D + i))
    (fun i => (ranks _ (Nat.le_add_right D i)).1)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p => (PrimeSpectrum.basicOpen (a p) : Set (PrimeSpectrum A)))
    (fun p => (PrimeSpectrum.basicOpen (a p)).isOpen)
    (fun p _ => Set.mem_iUnion.mpr ⟨p, inside p⟩)
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨Fin (Fintype.card ↥s), inferInstance, fun i => a (e i).val, ?_, fun i => ?_⟩
  · rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff, ← top_le_iff]
    intro p _
    obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
    obtain ⟨i, hi⟩ := e.surjective ⟨q, hq⟩
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
    rw [hi]
    exact h
  let x := e i
  let R := x.val.asIdeal.ResidueField
  let K := AlgebraicClosure R
  have point : fibrePoint A K = x.val := by
    apply PrimeSpectrum.ext
    change RingHom.ker (algebraMap A K) = x.val.asIdeal
    rw [IsScalarTower.algebraMap_eq A R K, ← RingHom.comap_ker,
      (RingHom.injective_iff_ker_eq_bot _).mp (algebraMap R K).injective,
      ← RingHom.ker_eq_comap_bot]
    exact Ideal.ker_algebraMap_residueField _
  let g := ProjSpace.map A K n
  let j := pullback.snd ι g
  obtain ⟨J, graded, criterion, P, m, poly⟩ :=
    exists_ideal_forall_mem_iff_app_awayToSection_eq_zero_and_polynomial n K _ j inferInstance
  obtain ⟨F, field, _, J', graded', _, dims⟩ :=
    exists_small_field_homogeneous_ideal_finrank_piece_eq n K J graded
  have witness : IsHilbPoly n P := by
    refine ⟨F, field, J', graded', m, fun d hd => ?_⟩
    rw [dims d, poly d hd]
  refine ⟨P, witness, max D m, ?_⟩
  intro k _ _ _ unit Y u e closed pb overBase I _ chart d hd
  obtain ⟨hdD, hdm⟩ := max_le_iff.mp hd
  have compare := (ranks d hdD).2
  have refRank := compare K _ j (pullback.fst ι g)
    ((IsPullback.of_hasPullback ι g).paste_vert (ProjSpace.isPullback_map A K n))
    pullback.condition J criterion
  have mem : fibrePoint A k ∈ PrimeSpectrum.basicOpen (a x.val) := fun h => unit.ne_zero h
  rw [← poly d hdm, compare k Y u e pb overBase I chart, refRank, point]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hdD
  exact congrArg (Nat.cast : ℕ → ℚ) (same x.val _ mem i)

end AlgebraicGeometry.HilbertFunctor
