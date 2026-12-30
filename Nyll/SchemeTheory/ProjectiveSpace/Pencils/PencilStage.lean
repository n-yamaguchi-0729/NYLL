/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.LineStage
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PolynomialLine
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.SmoothPencil

/-!
# A finite field of definition for a smooth proper pencil

First descend the open in the line, then descend the whole family over
that model. Only the smooth locus enters here. The compactification of
the parameter curve is chosen later, over the final finite field.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SmoothPencil

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of K)} {j : Y ⟶ X} {Z : Set X}

/-- Arithmetic model of a geometric pencil, together with the Cartesian
squares for both the base and the total space of the family. -/
theorem exists_arithmetic_model (F : SmoothPencil p j Z)
    (k : Type u) [Field k] [Finite k] [Algebra k K] [IsAlgClosure k K] :
    ∃ (l : Type u) (_ : Field l) (_ : Algebra l K), Finite l ∧ IsAlgClosure l K ∧
      ∃ (U P : Scheme.{u}) (f : U ⟶ Spec (.of l)) (i : U ⟶ Spec (.of (Polynomial l)))
        (x : F.U.toScheme ⟶ U) (π : P ⟶ U) (y : F.P ⟶ P),
        IsAffine U ∧ IsIntegral U ∧ IsOpenImmersion i ∧
        i ≫ Spec.map (CommRingCat.ofHom (algebraMap l (Polynomial l))) = f ∧
        SmoothOfRelativeDimension 1 f ∧ IsSeparated f ∧
        IsPullback x (F.U.ι ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)))
          f (Spec.map (CommRingCat.ofHom (algebraMap l K))) ∧
        IsProper π ∧ Smooth π ∧ IsPullback y F.π π x := by
  have : IsAffine F.U.toScheme := F.affine
  have := F.proper
  have := F.smooth
  obtain ⟨k', hk', hk'K, hf, hc, T, a, d, ht, ha, st⟩ := exists_line_stage k F.U.ι
  obtain ⟨l, hl, hl', hlK, hfl, hcl, U, P, u, f, x, π, y, su, -, sx, -, sy⟩ :=
    exists_finite_field_stage _ _ _ st F.π
  obtain ⟨b, hb, hbf⟩ := open_line_base_change a u f su
  obtain ⟨t, hw⟩ := exists_polynomial_coordinates l
  have : Nonempty U := Nonempty.map (F.b ≫ x).base inferInstance
  have := affine_of_scalar_extension sx
  have := isIntegral_of_isOpenImmersion b
  obtain ⟨hp, hs⟩ := proper_smooth_of_scalar_extension sx sy
  refine ⟨l, hl, hlK, hfl, hcl, U, P, f, b ≫ t.hom, x, π, y, inferInstance,
    inferInstance, inferInstance, ?_, ?_, ?_, sx, hp, hs, sy⟩
  · rw [Category.assoc, hw, hbf]
  · rw [← hbf]
    let τ := 𝔸(ULift.{u} (Fin 1); Spec (.of l)) ↘ Spec (.of l)
    have : SmoothOfRelativeDimension 1 τ := AffineSpace.smoothOfRelativeDimension_fin 1
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (b ≫ τ))
  · rw [← hbf]
    infer_instance

end AlgebraicGeometry.SmoothPencil
