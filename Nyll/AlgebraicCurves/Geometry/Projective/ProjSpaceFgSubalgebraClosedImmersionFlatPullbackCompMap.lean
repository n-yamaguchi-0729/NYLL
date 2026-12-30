/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Tactic.Ext
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.Descent.FgSubalgebraProperFlatPullback
public import Nyll.SchemeTheory.Descent.FgSubalgebraHomPullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.ClosedImmersionFiniteSubalgebra
public import Nyll.SchemeTheory.ProjectiveSpace.BaseChange
import Nyll.SchemeTheory.ProjectiveSpace.CoefficientMapComposition

/-! # Descent of a flat closed subscheme of projective space

Descend the proper flat scheme first. Both the morphism and the closed
immersion refinements use the same change of projective coordinates.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.SubalgebraStages

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace

section

variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
  (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))

/-- Interpret a map between ordinary pullbacks as a map into projective space
over the intermediate ring. It suffices to compare its first projection over A. -/
private theorem refineCoordinates {R : Type u} [CommRing R] [Algebra R A]
    {W : Scheme.{u}} (w : W ⟶ Spec (.of R)) {r : Z ⟶ W}
    (sq : IsPullback r (ι ≫ π A n) w specHomTop) (T : Subalgebra R A)
    (a : pullback w (specHomTop (A := ↥T)) ⟶ pullback (π R n) (specHomTop (A := ↥T)))
    (over : a ≫ pullback.snd _ _ = pullback.snd _ _)
    (first : sq.isoPullback.hom ≫ leg (OrderHom.id : Subalgebra R A →o Subalgebra R A) w T ≫
      a ≫ pullback.fst _ _ = ι ≫ map R A n) :
    ∃ (m : pullback w (specHomTop (A := ↥T)) ⟶
          Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ↥T))
      (b : Z ⟶ pullback w (specHomTop (A := ↥T))),
      m ≫ π ↥T n = pullback.snd _ _ ∧
      IsPullback b (ι ≫ π A n) (m ≫ π ↥T n) specHomTop ∧
      b ≫ m = ι ≫ map ↥T A n ∧ (IsClosedImmersion a → IsClosedImmersion m) := by
  let stages : Subalgebra R A →o Subalgebra R A := OrderHom.id
  let b := sq.isoPullback.hom ≫ leg stages w T
  have left : b ≫ pullback.fst w (specHom stages T) = r := by
    dsimp only [b]
    rw [Category.assoc, leg_fst, sq.isoPullback_hom_fst]
  have right : b ≫ pullback.snd w (specHom stages T) = (ι ≫ π A n) ≫ specLeg stages T := by
    dsimp only [b]
    rw [Category.assoc, leg_snd, ← Category.assoc, sq.isoPullback_hom_snd]
  have cart : IsPullback b (ι ≫ π A n) (pullback.snd w (specHom stages T)) (specLeg stages T) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst w (specHom stages T))
      (h₂₂ := specHom stages T) (v₁₃ := w) ?_ right (IsPullback.of_hasPullback w (specHom stages T))
    rw [left, specLeg_specHom]
    exact sq
  have coords := isPullback_map R ↥T n
  let m := a ≫ coords.isoPullback.inv
  have base : m ≫ π ↥T n = pullback.snd w (specHom stages T) := by
    dsimp only [m]
    rw [Category.assoc, coords.isoPullback_inv_snd, over]
    rfl
  refine ⟨m, b, base, ?_, coords.hom_ext ?_ ?_, fun closed => ?_⟩
  · rw [base]
    exact cart
  · dsimp only [m, b]
    simp only [Category.assoc,
      map_comp_of_algebraMap_comp_eq R ↥T A n rfl]
    erw [Category.assoc, Category.assoc, Category.assoc, coords.isoPullback_inv_fst]
    exact first
  · erw [Category.assoc b, base, right, Category.assoc ι (map ↥T A n),
      (isPullback_map ↥T A n).w, Category.assoc]
  · dsimp only [m]
    infer_instance

/-- The closed immersion condition can be checked after identifying both
pullbacks with the schemes in the original square. -/
private theorem descendClosed [IsClosedImmersion ι] (R : Subalgebra ℤ A) (fg : R.FG)
    {W : Scheme.{u}} (m : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ↥R))
    [IsProper (m ≫ π ↥R n)] [Flat (m ≫ π ↥R n)] {r : Z ⟶ W}
    (sq : IsPullback r (ι ≫ π A n) (m ≫ π ↥R n) specHomTop)
    (comm : r ≫ m = ι ≫ map ↥R A n) :
    ∃ (A₀ : Subalgebra ℤ A), A₀.FG ∧
      ∃ (Z₀ : Scheme.{u}) (ι₀ : Z₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ↥A₀)) (g
        : Z ⟶ Z₀),
        IsClosedImmersion ι₀ ∧ Flat (ι₀ ≫ ProjSpace.π ↥A₀ n) ∧ LocallyOfFinitePresentation (ι₀ ≫
          ProjSpace.π ↥A₀ n) ∧
        IsPullback g (ι ≫ ProjSpace.π A n) (ι₀ ≫ ProjSpace.π ↥A₀ n)
          (Spec.map (CommRingCat.ofHom (algebraMap ↥A₀ A))) ∧
        g ≫ ι₀ = ι ≫ ProjSpace.map ↥A₀ A n := by
  have ft := (Subalgebra.fg_iff_finiteType R).mp fg
  have : IsNoetherianRing ↥R := Algebra.FiniteType.isNoetherianRing ℤ ↥R
  have : QuasiCompact m := QuasiCompact.of_comp m (π ↥R n)
  have : QuasiSeparated m := QuasiSeparated.of_comp m (π ↥R n)
  have : LocallyOfFiniteType m := locallyOfFiniteType_of_comp m (π ↥R n)
  have coords := isPullback_map ↥R A n
  obtain ⟨T, gen, _, closed⟩ :=
    IsClosedImmersion.exists_fg_subalgebra_of_isClosedImmersion_pullback_map_of_quasiCompact
      (A := A) m (π ↥R n) (by
        intro a fst snd
        have eq : a = sq.isoPullback.inv ≫ ι ≫ coords.isoPullback.hom := by
          apply (cancel_epi sq.isoPullback.hom).mp
          rw [Iso.hom_inv_id_assoc]
          apply pullback.hom_ext
          · rw [Category.assoc, fst, ← Category.assoc, sq.isoPullback_hom_fst, comm,
              Category.assoc, coords.isoPullback_hom_fst]
          · rw [Category.assoc, snd, sq.isoPullback_hom_snd, Category.assoc,
              coords.isoPullback_hom_snd]
        rw [eq]
        infer_instance) ∅
  let a : pullback (m ≫ π ↥R n) (specHomTop (A := ↥T)) ⟶
      pullback (π ↥R n) (specHomTop (A := ↥T)) :=
    pullback.lift (pullback.fst _ _ ≫ m) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  have fst : a ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m := pullback.lift_fst _ _ _
  have snd : a ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  obtain ⟨i, b, base, cart, eq, preserve⟩ := refineCoordinates ι _ sq T a snd (by
    let stages : Subalgebra ↥R A →o Subalgebra ↥R A := OrderHom.id
    erw [fst]
    have step := leg_fst_assoc stages (m ≫ π ↥R n) T m
    exact (congrArg (sq.isoPullback.hom ≫ ·) step).trans (by rw [← Category.assoc,
      sq.isoPullback_hom_fst, comm]))
  have gen' := Algebra.FiniteType.trans ft ((Subalgebra.fg_iff_finiteType T).mp gen)
  refine ⟨T.restrictScalars ℤ, (Subalgebra.fg_iff_finiteType _).mpr gen', _, i, b,
    preserve (closed a fst snd), ?_, ?_, cart, eq⟩
  · change Flat (i ≫ π ↥T n)
    rw [base]
    infer_instance
  · change LocallyOfFinitePresentation (i ≫ π ↥T n)
    rw [base]
    infer_instance

end

attribute [local instance] ULift.algebra' in
theorem exists_fg_subalgebra_flat_closedImmersion_pullback
    {A : Type u} [CommRing A] (n : ℕ)
    (Z : Scheme.{u}) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))
    (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ ProjSpace.π A n))
    (hfp : LocallyOfFinitePresentation (ι ≫ ProjSpace.π A n)) :
    ∃ (A₀ : Subalgebra ℤ A), A₀.FG ∧
      ∃ (Z₀ : Scheme.{u}) (ι₀ : Z₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ↥A₀)) (g
        : Z ⟶ Z₀),
        IsClosedImmersion ι₀ ∧ Flat (ι₀ ≫ ProjSpace.π ↥A₀ n) ∧ LocallyOfFinitePresentation (ι₀ ≫
          ProjSpace.π ↥A₀ n) ∧
        IsPullback g (ι ≫ ProjSpace.π A n) (ι₀ ≫ ProjSpace.π ↥A₀ n)
          (Spec.map (CommRingCat.ofHom (algebraMap ↥A₀ A))) ∧
        g ≫ ι₀ = ι ≫ ProjSpace.map ↥A₀ A n := by
  have : IsNoetherianRing (ULift.{u} ℤ) :=
    isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  obtain ⟨R, fg, _, W, w, r, proper, flat, sq⟩ :=
    ProperFlatFinitePresentationDescent (A₀ := ULift.{u} ℤ) (ι ≫ π A n) ∅
  have ft := (Subalgebra.fg_iff_finiteType R).mp fg
  have : IsNoetherianRing ↥R := Algebra.FiniteType.isNoetherianRing (ULift.{u} ℤ) ↥R
  have coords := isPullback_map ↥R A n
  let f := sq.isoPullback.inv ≫ ι ≫ coords.isoPullback.hom
  obtain ⟨T, gen, _, a, over, square⟩ :=
    exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
      (A := A) w (π ↥R n) f (by
        dsimp only [f]
        rw [Category.assoc, Category.assoc, coords.isoPullback_hom_snd,
          sq.isoPullback_inv_snd]) ∅
  let stages : Subalgebra ↥R A →o Subalgebra ↥R A := OrderHom.id
  have eq := square _ _ (leg_fst stages w T) (leg_snd stages w T)
    (leg_fst stages (π ↥R n) T) (leg_snd stages (π ↥R n) T)
  obtain ⟨m, b, base, cart, compat, _⟩ := refineCoordinates ι w sq T a over (by
    erw [← Category.assoc (leg stages w T) a, eq]
    dsimp only [f]
    erw [Category.assoc, leg_fst stages (π ↥R n) T, Category.assoc, Category.assoc,
      coords.isoPullback_hom_fst, Iso.hom_inv_id_assoc])
  have hp : IsProper (m ≫ π ↥T n) := by rw [base]; infer_instance
  have hf : Flat (m ≫ π ↥T n) := by rw [base]; infer_instance
  have liftFinite : Algebra.FiniteType ℤ (ULift.{u} ℤ) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId ℤ (ULift.{u} ℤ)) (fun x => ⟨x.down, rfl⟩)
  have gen' := Algebra.FiniteType.trans (Algebra.FiniteType.trans liftFinite ft)
    ((Subalgebra.fg_iff_finiteType T).mp gen)
  have hp' : IsProper (m ≫ π ↥(T.restrictScalars ℤ) n) := hp
  have hf' : Flat (m ≫ π ↥(T.restrictScalars ℤ) n) := hf
  exact @descendClosed _ _ _ _ ι hι (T.restrictScalars ℤ)
    ((Subalgebra.fg_iff_finiteType _).mpr gen')
    _ m hp' hf' _ cart compat

end AlgebraicGeometry.ProjSpace

end
