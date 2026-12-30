/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Points.FibreH0RankTensorPowEqHilbertFunctionOfPointGeomFibre
public import Nyll.AlgebraicCurves.Hilbert.UniformCoverGeomFibreIdealEqPoint

/-! # A cover with eventual polynomial ranks of geometric fibres -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicCurves.Hilbert.Proofs.HilbertPolynomialRanks.GotzReg

universe u

namespace AlgebraicGeometry

open HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For large degrees, a polynomial realised as a graded rank takes natural values. -/
private theorem polynomial_rank {n : ℕ} {P : Polynomial ℚ} (h : IsHilbPoly n P) (m : ℕ) :
    ∃ D, ∀ d ≥ D, (hilbertFunctionOf n P m d : ℚ) = P.eval (d : ℚ) := by
  obtain ⟨K, _, I, _, d, hdim⟩ := h
  refine ⟨max m d, fun j hj => ?_⟩
  obtain ⟨hm, hd⟩ := max_le_iff.mp hj
  simp only [hilbertFunctionOf, not_lt.mpr hm, ite_false]
  rw [← hdim j hd, Int.floor_natCast, Int.toNat_natCast]

private theorem cover_of_presentation
    {A : Type u} [CommRing A] {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    {L : X.Modules} (line : Scheme.Modules.IsInvertible L) {n : ℕ}
    (b : L.ProjPresentation f n) (closed : IsClosedImmersion b.toProj)
    (flat : Flat f) (fp : LocallyOfFinitePresentation f) :
    ∃ (J : Type) (_ : Fintype J) (r : J → A) (_ : Ideal.span (Set.range r) = ⊤)
      (P : J → Polynomial ℚ), ∀ (j : J) (k : Type u) [Field k] [IsAlgClosed k] (sk : A →+* k),
      IsUnit (sk (r j)) → ∃ D, ∀ d ≥ D,
      (Scheme.Modules.geomFibreH0Finrank f (L.iteratedRightTensor d) k sk : ℚ) =
        (P j).eval (d : ℚ) := by
  obtain ⟨cutoff, uniform⟩ := exists_uniform_cover_geomFibre_ideal_eq_point.{u} n
  obtain ⟨J, finite, r, span, localData⟩ := uniform A X b.toProj closed
    (by rwa [b.toProj_π]) (by rwa [b.toProj_π])
  choose P witness fibre using localData
  refine ⟨J, finite, r, span, P, fun j k _ _ sk hu => ?_⟩
  let _ := sk.toAlgebra
  let m := cutoff (P j)
  obtain ⟨q, Z, i, e, hi, square, cmp, charts⟩ := fibre j m le_rfl k hu
  rw [b.toProj_π] at square
  obtain ⟨a, rank⟩ :=
    exists_forall_geomFibreH0Finrank_tensorPow_eq_hilbertFunctionOf_of_point_geomFibre
      line b q i hi e square cmp charts
  obtain ⟨c, eval⟩ := polynomial_rank (witness j) m
  refine ⟨max a c, fun d hd => ?_⟩
  obtain ⟨ha, hc⟩ := max_le_iff.mp hd
  exact (congrArg (fun x : ℕ => (x : ℚ)) (rank d ha)).trans (eval d hc)

theorem exists_cover_geomFibreH0Finrank_tensorPow_eq_eval
    (S : Type u) [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S))
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ :
      Scheme.Modules.ClosedImmersionBySections 𝓛X f)
    (S' : Type u) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (ψ : S →+* S') (hs : s = Spec.map (CommRingCat.ofHom ψ))
    (Z : Scheme.{u}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫
      pullback.snd f s))
    (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) :
    ∃ (J : Type) (_ : Fintype J) (r : J → S') (_ : Ideal.span (Set.range r) = ⊤) (Pj : J →
      Polynomial ℚ),
      ∀ (j : J) (k : Type u) [Field k] [IsAlgClosed k] (sk : S' →+* k), IsUnit (sk (r j)) →
        ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
          ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
            (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
              (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ)
                : ℚ) =
            (Pj j).eval (d : ℚ) := by
  obtain ⟨n, b, closed⟩ := hX₂
  let _ := ψ.toAlgebra
  have sq : IsPullback (pullback.fst f s) (pullback.snd f s) f
      (Spec.map (CommRingCat.ofHom (algebraMap S S'))) := by
    rw [RingHom.algebraMap_toAlgebra, ← hs]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨a, _, comp, pb⟩ := Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback sq b
  have : IsClosedImmersion a.toProj := MorphismProperty.of_isPullback pb closed
  have : IsClosedImmersion ι := hι
  let d := (b.pullAlong (ι ≫ pullback.fst f s)).overLift (ι ≫ a.toProj)
    (show (ι ≫ a.toProj) ≫ ProjSpace.π S' n = ι ≫ pullback.snd f s by
      rw [Category.assoc, a.toProj_π])
    (by
      change (ι ≫ a.toProj) ≫ ProjSpace.map S S' n = (ι ≫ pullback.fst f s) ≫ b.toProj
      rw [Category.assoc, comp, Category.assoc])
  exact cover_of_presentation (hX₁.pullback _) d
    (inferInstanceAs (IsClosedImmersion (ι ≫ a.toProj))) hfl hfp

end AlgebraicGeometry
