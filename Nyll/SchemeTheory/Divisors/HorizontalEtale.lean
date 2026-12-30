/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.ArithmeticBoundaryEtale

/-!
# Horizontal boundary components after finite etale pullback

Every irreducible component of the pullback of a horizontal boundary maps
onto an irreducible component downstairs.  Consequently its composite with
the structural morphism has dense range.  The statement is made directly
for the pulled-back ideal sheaf, before packaging it as an effective Cartier
divisor.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

namespace Scheme.EffectiveCartierDivisor

variable {X Y S : Scheme.{u}}

/-- Horizontal irreducible components remain horizontal after finite etale
pullback. -/
theorem comap_components_denseRange_of_isHorizontalOver
    (D : EffectiveCartierDivisor X) (p : X ⟶ S)
    (f : Y ⟶ X) [IsFiniteEtale f] (hD : D.IsHorizontalOver p) :
    ∀ (Z : Set (D.val.comap f).subscheme)
      (hZ : Z ∈ irreducibleComponents (D.val.comap f).subscheme),
      DenseRange ((D.val.comap f).componentToBase (f ≫ p) Z hZ) := by
  intro Z hZ
  obtain ⟨W, hW, himage⟩ :=
    D.val.exists_irreducibleComponent_image_comapSubschemeTo_eq f Z hZ
  apply Dense.mono (s₁ := Set.range (D.val.componentToBase p W hW))
  · rintro _ ⟨w, rfl⟩
    have hwW : w.val ∈ W := by
      have hwSupport := w.property
      change w.val ∈ (IdealSheafData.vanishingIdeal
        ⟨W, isClosed_of_mem_irreducibleComponents W hW⟩).support at hwSupport
      change w.val ∈ W at hwSupport
      exact hwSupport
    have hwImage : w.val ∈ D.val.comapSubschemeTo f '' Z := by
      rw [himage]
      exact hwW
    obtain ⟨y, hyZ, hgy⟩ := hwImage
    let z : (D.val.comap f).subscheme.reducedIrreducibleComponent Z hZ :=
      ⟨y, by
        change y ∈ (IdealSheafData.vanishingIdeal
          ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).support
        change y ∈ Z
        exact hyZ⟩
    refine ⟨z, ?_⟩
    change p (f ((D.val.comap f).subschemeι y)) = p (D.val.subschemeι w.val)
    have hpoint : f ((D.val.comap f).subschemeι y) = D.val.subschemeι w.val := by
      rw [← Scheme.Hom.comp_apply,
        ← D.val.comapSubschemeTo_subschemeι]
      simpa only [Scheme.Hom.comp_apply] using
        congrArg D.val.subschemeι hgy
    rw [hpoint]
  · exact hD W hW

end Scheme.EffectiveCartierDivisor

end AlgebraicGeometry

end
