/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Sheaves.CommRingCat
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Tactic.Ring
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom

public import Nyll.SchemeTheory.Divisors.CartierProducts

/-! # Graded multiplication by regular chart coefficients -/

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_rO)

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem cancelOnOpen {X : Scheme.{u}} {U W : X.Opens} (aff : IsAffineOpen U)
    (h : W ≤ U) (a : Γ(X, U)) (reg : ∀ b, a * b = 0 → b = 0) :
    IsLeftRegular (rO h a) := by
  have good : IsRegular a := by
    apply (Commute.isRegular_iff (Commute.all a)).mpr
    intro b c eq
    exact sub_eq_zero.mp (reg _ (by rw [mul_sub, sub_eq_zero]; exact eq))
  intro b c eq
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x hx
  obtain ⟨V, av, hv, sub⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  have atV := Scheme.IdealSheafData.isRegular_restrict (X := X)
    (U := ⟨U, aff⟩) (V := ⟨V, av⟩) (sub.trans h) a good
  have localEq : rO sub b = rO sub c := by
    apply atV.left
    have test := congrArg (rO sub) eq
    rw [map_mul, map_mul, rO_rO] at test
    exact test
  have test := congrArg (X.presheaf.germ V x hv) localEq
  unfold rO at test
  exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE sub) x hv b).symm.trans
    (test.trans (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE sub) x hv c))

private theorem productLaw {R : Type*} [CommRing R] {x y u v a : R} {d e : ℕ}
    (h : x = a ^ e * y) (k : u = a ^ d * v) : x * u = a ^ (d + e) * (y * v) := by
  rw [h, k, add_comm, pow_add, mul_mul_mul_comm]

theorem exists_hom_twist_val_eq_mul_and_injective_of_cocycle
    {A : Type u} [CommRing A] {N : ℕ} {Z : Scheme.{u}}
    (π : Z ⟶ Spec (.of A)) (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
      [IsAffineHom ι]
    (e : ℕ) (t : ∀ i : Fin (N + 1), Γ(Z, ProjSpace.pullbackChart ι i))
    (htc : ∀ i j : Fin (N + 1),
      rO (inf_le_left : ProjSpace.pullbackChart ι i ⊓ ProjSpace.pullbackChart ι
        j ≤ _) (t i)
        = rO (inf_le_left : ProjSpace.pullbackChart ι i ⊓
          ProjSpace.pullbackChart ι j ≤ _)
            (ProjSpace.frameUnit ι i j) ^ e
          * rO (inf_le_right : ProjSpace.pullbackChart ι i ⊓
            ProjSpace.pullbackChart ι j ≤ _) (t j))
    (hnz : ∀ (i : Fin (N + 1)) (y : Γ(Z, ProjSpace.pullbackChart ι i)), t i * y = 0 → y = 0) (d :
      ℕ) :
    ∃ μ : OModulePresheaf.Hom (ProjSpace.twist π ι d) (ProjSpace.twist π ι (d + e)),
      (∀ (U : Z.Opens) (g : (ProjSpace.twist π ι d).obj U) (i : Fin (N + 1)),
        (μ.app U g).val i
          = rO (inf_le_right : U ⊓ ProjSpace.pullbackChart ι i ≤ _) (t i) *
            g.val i) ∧
      (∀ U : Z.Opens, Function.Injective (μ.app U)) := by
  let factor (U : Z.Opens) (i : Fin (N + 1)) :=
    rO (inf_le_right : U ⊓ pullbackChart ι i ≤ _) (t i)
  let act (U : Z.Opens) (g : twistObj π ι d U) : twistObj π ι (d + e) U :=
    ⟨fun i => factor U i * g.val i, by
      intro i j
      have tr := congrArg (rO (inf_le_inf_right (pullbackChart ι j)
        (inf_le_right : U ⊓ pullbackChart ι i ≤ pullbackChart ι i))) (htc i j)
      simp only [factor, map_mul, map_pow, rO_rO] at tr ⊢
      exact productLaw tr (g.compat i j)⟩
  have scalars (U : Z.Opens) (r : Γ(Z, U)) (g : twistObj π ι d U) :
      act U (r • g) = r • act U g :=
    twistObj.ext (funext fun i => mul_left_comm (factor U i) (rO inf_le_left r) (g.val i))
  let μ : OModulePresheaf.Hom (twist π ι d) (twist π ι (d + e)) :=
    { app := fun U =>
        { toFun := act U
          map_add' := fun g h => twistObj.ext (funext fun i =>
            mul_add (factor U i) (g.val i) (h.val i))
          map_smul' := fun r g => by
            let := Scheme.TwoAffineOpenCover.algebraOfHom π U
            exact scalars U (algebraMap A Γ(Z, U) r) g }
      app_smul := scalars
      naturality := fun {U W} h => LinearMap.ext fun g => twistObj.ext (funext fun i => by
        let k := inf_le_inf_right (pullbackChart ι i) h
        change factor U i * rO k (g.val i) = rO k (factor W i * g.val i)
        rw [map_mul]
        exact congrArg (· * rO k (g.val i))
          (rO_rO inf_le_right k (t i)).symm) }
  refine ⟨μ, fun _ _ _ => rfl, fun U g h eq => twistObj.ext (funext fun i => ?_)⟩
  exact cancelOnOpen (isAffineOpen_pullbackChart ι i) inf_le_right (t i) (hnz i)
    (congrArg (fun z : twistObj π ι (d + e) U => z.val i) eq)

end AlgebraicGeometry.ProjSpace
