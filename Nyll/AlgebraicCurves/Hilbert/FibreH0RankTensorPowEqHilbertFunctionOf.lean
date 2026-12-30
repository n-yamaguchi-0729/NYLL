/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.HomogeneousSectionsH0
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Tactic.Ext
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisedAbelianScheme
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.FibreH0RankIdEqFinrankSections
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.SectionsTopEquivH0Modules
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.ProjPresentationLinearMapSectionsTensorPowTwistObj
public import Nyll.SchemeTheory.HomologicalAlgebra.FiniteDimensionalExactSequences
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceLinearMapHomogeneousSubmoduleTwistObjTopValEq
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceH0TwistHomogeneousValEq

/-! # Sections of twists as homogeneous quotients

Compare Čech kernels on the chart intersections, then present the twist's
sections by forms. The comparison only requires equations in high degree.
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory.MonoidalCategory

universe u

/-- Tensor iteration with the new factor on the right, starting from the unit module. -/
noncomputable abbrev Scheme.Modules.iteratedRightTensor {X : Scheme.{u}} (L : X.Modules) :
    ℕ → X.Modules :=
  Nat.rec (motive := fun _ => X.Modules) (𝟙_ X.Modules) (fun _ M => M ⊗ L)

theorem Scheme.Modules.iteratedRightTensor_eq {X : Scheme.{u}} (L : X.Modules) (d : ℕ) :
    L.iteratedRightTensor d = L.tensorPow d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg (fun M => M ⊗ L) ih

namespace HilbertFunctor

open MvPolynomial CategoryTheory CategoryTheory.MonoidalCategory
open Scheme.Modules (toOModulePresheaf)
open ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {Z : Scheme.{u}} {n : ℕ}

/-- In high degrees, ideal membership is detected on all standard charts. -/
abbrev ChartAgreement (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k))
    (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (m : ℕ) : Prop :=
  ∀ d ≥ m, ∀ (F : MvPolynomial (Fin (n + 1)) k) (h : F.IsHomogeneous d),
    F ∈ I ↔ ∀ i, HomogeneousChartSections.pullAway ι i
      (HomogeneousChartSections.frac d ⟨F, h⟩ i) = 0

/-- The comparison on chart intersections restricts to an equivalence of cocycles. -/
private theorem twistKernel {f : Z ⟶ Spec (.of k)} [IsSeparated f] {L : Z.Modules}
    (b : L.ProjPresentation f n)
    (φ : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k)) [IsAffineHom φ]
    (eq : b.toProj = φ) (d : ℕ) :
    Nonempty (↥((toOModulePresheaf f (L.tensorPow d)).H0 (stdCoverPullback φ)) ≃ₗ[k]
      ↥((ProjSpace.twist f φ d).H0 (stdCoverPullback φ))) := by
  subst φ
  let U := stdCoverPullback b.toProj
  let F := toOModulePresheaf f (L.tensorPow d)
  let G := ProjSpace.twist f b.toProj d
  obtain ⟨v, _, natural, bij⟩ := b.exists_linearMap_sections_tensorPow_twistObj d
  let hom : OModulePresheaf.Hom F G :=
    { app := fun W =>
        { toFun := fun x => v W x
          map_add' := fun x y => (v W).map_add x y
          map_smul' := fun r x =>
            (v W).map_smul ((Scheme.TwoAffineOpenCover.algebraOfHom f W).algebraMap r) x }
      app_smul := fun W r x => (v W).map_smul r x
      naturality := fun h => LinearMap.ext fun x => natural _ _ h x }
  let e (q : ℕ) : F.cochain U q ≃ₗ[k] G.cochain U q :=
    LinearEquiv.piCongrRight fun s : U.Idx q =>
      LinearEquiv.ofBijective (hom.app (U.inter s))
        (bij _ (s.val 0).down (U.inter_le s 0))
  refine ⟨LinearEquiv.cochainKernelEquiv (F.d U) (G.d U) e ?_ 0⟩
  exact fun q x => LinearMap.congr_fun (hom.toAffHom.cochainMap_comp_d U q) x

/-- Dimension of sections of a tensor power on the identity fibre. -/
noncomputable abbrev iteratedTensorRank (f : Z ⟶ Spec (.of k)) (L : Z.Modules) (d : ℕ) : ℕ :=
  Scheme.Modules.geomFibreH0Finrank f
    (L.iteratedRightTensor d)
    k (RingHom.id k)

theorem eventual_sections_rank (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k))
    (closed : IsClosedImmersion ι) {I : Ideal (MvPolynomial (Fin (n + 1)) k)}
    {m : ℕ} (agreement : ChartAgreement ι I m)
    (L : Z.Modules) (line : Scheme.Modules.IsInvertible L)
    (b : L.ProjPresentation (ι ≫ ProjSpace.π k n) n) (eq : b.toProj = ι) :
    ∃ D, ∀ d ≥ D, iteratedTensorRank (ι ≫ ProjSpace.π k n) L d =
      Module.finrank k (piece I d) := by
  have : IsClosedImmersion ι := closed
  obtain ⟨r, represent⟩ :=
    exists_forall_H0_twist_exists_isHomogeneous_forall_val_eq_of_isClosedImmersion ι
  refine ⟨max m r, fun d hd => ?_⟩
  obtain ⟨above, large⟩ := max_le_iff.mp hd
  obtain ⟨sections, values, _⟩ := exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq ι d
  obtain ⟨eval, formula⟩ :=
    HomogeneousSectionsH0.exists_theta_of_section_map ι d sections values
  have surj : Function.Surjective eval := by
    intro c
    obtain ⟨p, hp, h⟩ := represent d large c.val c.property
    refine ⟨⟨p, hp⟩, Subtype.ext (funext fun s => twistObj.ext (funext fun i => ?_))⟩
    exact (formula ⟨p, hp⟩ s i).trans (h s i).symm
  have ker : relations I d = LinearMap.ker eval := by
    refine Submodule.ext fun x => ?_
    exact (agreement d above x.val x.property).trans
      ((HomogeneousSectionsH0.theta_eq_zero_iff eval formula x).symm.trans LinearMap.mem_ker.symm)
  let pieceToTwist := (Submodule.quotEquivOfEq _ _ ker).trans (eval.quotKerEquivOfSurjective surj)
  obtain ⟨tw⟩ := twistKernel b ι eq d
  let f := ι ≫ ProjSpace.π k n
  let := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f (L.tensorPow d) ⊤
  unfold iteratedTensorRank
  rw [Scheme.Modules.iteratedRightTensor_eq,
    Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections k
    (ι ≫ ProjSpace.π k n) _ (line.tensorPow d)]
  exact (((OModulePresheaf.sectionsEquivH0 f (L.tensorPow d) (stdCoverPullback ι)).trans tw).trans
    pieceToTwist.symm).finrank_eq

theorem exists_forall_geomFibreH0Finrank_tensorPow_eq_hilbertFunctionOf_of_point
    (n : ℕ) (P : Polynomial ℚ) (m : ℕ) (k : Type u) [Field k] [IsAlgClosed k]
    (q : Point k n (hilbertFunctionOf n P m))
    (Z : Scheme.{u}) (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k))
    (hι : IsClosedImmersion ι) (hZ : ChartAgreement ι q.I m)
    (L : Z.Modules) (hL : Scheme.Modules.IsInvertible L)
    (b : L.ProjPresentation (ι ≫ ProjSpace.π k n) n) (hb : b.toProj = ι) :
    ∃ D, ∀ d ≥ D, iteratedTensorRank (ι ≫ ProjSpace.π k n) L d =
      hilbertFunctionOf n P m d := by
  obtain ⟨D, eq⟩ := eventual_sections_rank ι hι hZ L hL b hb
  refine ⟨D, fun d hd => (eq d hd).trans ?_⟩
  let p : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
  exact (congrFun (Module.rankAtStalk_eq_finrank_of_free (M := piece q.I d)
    (R := k)) p).symm.trans (q.rankAtStalk_piece d p)

end HilbertFunctor
end AlgebraicGeometry
