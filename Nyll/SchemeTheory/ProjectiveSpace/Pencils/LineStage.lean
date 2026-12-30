/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.FiniteFieldStage
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.FieldDescent
public import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Spreading out a parameter open of the affine line

Descend the open immersion along the field extension. A second field
extension may be required to descend the family, so also record how to
carry an open embedding of the base along that extension.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.SmoothPencil

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X X₀ : Scheme.{u}}

/-- A Cartesian base change of an open on the affine line is still
an open on the affine line, with the specified structure map. -/
theorem open_line_base_change (i : X₀ ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of k)))
    [IsOpenImmersion i] (x : X ⟶ X₀) (p : X ⟶ Spec (.of K))
    (s : IsPullback x p (i ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    ∃ j : X ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of K)), IsOpenImmersion j ∧
      j ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)) = p := by
  let r := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have t := AffineSpace.isPullback_map (n := ULift.{u} (Fin 1)) r
  have h := s.of_bot' t
  exact ⟨_, MorphismProperty.of_isPullback (P := @IsOpenImmersion) h inferInstance,
    t.lift_snd _ _ _⟩

/-- An affine open of the parameter line descends over a finite extension. -/
theorem exists_line_stage (k : Type u) [Field k] [Finite k] [Algebra k K] [IsAlgClosure k K]
    [IsAffine X] (i : X ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of K))) [IsOpenImmersion i] :
    ∃ (l : Type u) (_ : Field l) (_ : Algebra l K), Finite l ∧ IsAlgClosure l K ∧
      ∃ (U : Scheme.{u}) (j : U ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of l))) (x : X ⟶ U),
        IsAffine U ∧ IsOpenImmersion j ∧
        IsPullback x (i ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)))
          (j ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of l)) ↘ Spec (.of l)))
          (Spec.map (CommRingCat.ofHom (algebraMap l K))) := by
  let r := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have t := AffineSpace.isPullback_map (n := ULift.{u} (Fin 1)) r
  obtain ⟨l, hl, hkl, hlK, hf, hc, T, U, a, b, e, j, x, st, -, sb, -, sj⟩ :=
    exists_finite_field_stage _ _ _ t i
  have : IsOpenImmersion j := open_of_scalar_extension sb sj
  have su := sj.paste_vert sb
  have := affine_of_scalar_extension su
  have w := AffineSpace.isPullback_map (n := ULift.{u} (Fin 1))
    (Spec.map (CommRingCat.ofHom (algebraMap k l)))
  let z := st.isoIsPullback _ _ w
  refine ⟨l, hl, hlK, hf, hc, U, j ≫ z.hom, x, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, show z.hom ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of l)) ↘ Spec (.of l)) =
    b from st.isoIsPullback_hom_snd _ _ w]
  exact su

end AlgebraicGeometry.SmoothPencil
