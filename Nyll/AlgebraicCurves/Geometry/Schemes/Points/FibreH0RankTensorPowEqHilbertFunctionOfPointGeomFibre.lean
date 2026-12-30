/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Hilbert.FibreH0RankTensorPowEqHilbertFunctionOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.FibreH0RankEqPullback
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationBaseChange
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerComparison

/-! # Geometric fibre ranks from a projective presentation

The rank comparison needs only a presentation on the family and a projective
map on the fibre which lifts its pullback. This works independently of the
construction of the family or its embedding.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry

open HilbertFunctor

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_forall_geomFibreH0Finrank_tensorPow_eq_hilbertFunctionOf_of_point_geomFibre
    {A : Type u} [CommRing A] {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    {L : X.Modules} (line : Scheme.Modules.IsInvertible L)
    {n : ℕ} (b : L.ProjPresentation f n)
    {k : Type u} [Field k] [IsAlgClosed k] [Algebra A k]
    {P : Polynomial ℚ} {m : ℕ} (q : Point k n (hilbertFunctionOf n P m))
    {Z : Scheme.{u}} (i : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    (closed : IsClosedImmersion i) (e : Z ⟶ X)
    (sq : IsPullback e (i ≫ ProjSpace.π k n) f (Spec.map (CommRingCat.ofHom (algebraMap A k))))
    (comm : e ≫ b.toProj = i ≫ ProjSpace.map A k n) (charts : ChartAgreement i q.I m) :
    ∃ D, ∀ d ≥ D, Scheme.Modules.geomFibreH0Finrank f (L.iteratedRightTensor d) k
      (algebraMap A k) = hilbertFunctionOf n P m d := by
  let d := (b.pullAlong e).overLift i rfl comm.symm
  obtain ⟨D, rank⟩ :=
    exists_forall_geomFibreH0Finrank_tensorPow_eq_hilbertFunctionOf_of_point
      n P m k q Z i closed charts _ (line.pullback e) d rfl
  refine ⟨D, fun j hj => ?_⟩
  have transport := Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback (algebraMap A k)
    f (i ≫ ProjSpace.π k n) e sq _ _ (Scheme.Modules.pullbackTensorPowIso e L j) k (RingHom.id k)
  rw [RingHom.id_comp] at transport
  rw [Scheme.Modules.iteratedRightTensor_eq, ← transport, ← Scheme.Modules.iteratedRightTensor_eq]
  exact rank j hj

end AlgebraicGeometry
