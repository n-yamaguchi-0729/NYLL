/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.EdgeVanishing
public import Nyll.EtaleCohomology.Sites.AbelianUniverse
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.LerayEdgeInjective

/-!
# Global sections of the higher direct image boundary

The input is a bound on the cohomology of the higher direct images of
the original sheaf. The quotient of its injective embedding need not be
torsion. The bound for its direct images is proved here, so that the
argument can be iterated.
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

namespace EtaleCohomology.Families

open scoped EtaleCohomology.Sites.AbelianUniverse

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Sheaf (smallEtaleTopology Y) Ab.{u + 1})
    (K : Sheaf (smallEtaleTopology X) Ab.{u + 1})

/-- The isomorphisms of higher direct images obtained from the embedding
into an injective start in degree one. -/
theorem isIso_directImageδ_hull (n : ℕ) :
    IsIso (directImageδ g (injectiveHullSeq_shortExact K) (n + 1)) := by
  have := mono_directImageδ g (injectiveHullSeq_shortExact K) (n + 1)
    (isZero_rightDerived_succ_of_injective g n (Injective.under K))
  have := epi_directImageδ g (injectiveHullSeq_shortExact K) (n + 1)
    (isZero_rightDerived_succ_of_injective g (n + 1) (Injective.under K))
  exact isIso_of_mono_of_epi _

/-- Dimension shifting for the global sections of the actual direct image
boundary, including the first step where it need not be a monomorphism. -/
theorem lift_directImageδ_hull
    (h : ∀ n a, Subsingleton (Ext.{u + 1} U
      (((smallEtalePushforwardAb g).rightDerived n).obj K) (a + 2))) :
    (∀ n (x : U ⟶ ((smallEtalePushforwardAb g).rightDerived (n + 1)).obj K),
      ∃ y, y ≫ directImageδ g (injectiveHullSeq_shortExact K) n = x) ∧
    ∀ n a, Subsingleton (Ext.{u + 1} U
      (((smallEtalePushforwardAb g).rightDerived n).obj (injectiveHullSeq K).X₃) (a + 2)) := by
  let S := injectiveHullSeq K
  have hS := injectiveHullSeq_shortExact K
  let F := smallEtalePushforwardAb g
  let R := F.rightDerived 0
  let D := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F
  have : R.Additive := D.additive 0
  have hm : Mono (R.map S.f) := D.mono_map_f hS
  have hi : Injective (R.obj S.X₂) :=
    Injective.of_iso (asIso (zeroUnit g (Injective.under K))) inferInstance
  have he := epi_directImageδ g hS 0 (isZero_rightDerived_succ_of_injective g 0 (Injective.under K))
  have hx : (S.map R).Exact := D.exact_map hS 0
  have hl := lift_of_two_step_exact U (R.map S.f) (R.map S.g) (directImageδ g hS 0)
    (hfg := (S.map R).zero) hx (exact_directImageδ g hS 0) (h 0) (h 1)
  constructor
  · rintro (_ | n) x
    · exact hl.1 x
    · have := isIso_directImageδ_hull g K n
      exact ⟨x ≫ inv (directImageδ g hS (n + 1)), by rw [Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]⟩
  · rintro (_ | n) a
    · exact hl.2 a
    · let d := directImageδ g hS (n + 1)
      have : IsIso d := isIso_directImageδ_hull g K n
      refine ⟨fun x y => ?_⟩
      have e := (h (n + 2) a).elim (x.comp (Ext.mk₀ d) (add_zero _))
        (y.comp (Ext.mk₀ d) (add_zero _))
      have := congrArg (fun z => z.comp (Ext.mk₀ (inv d)) (add_zero _)) e
      simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id,
        Ext.comp_mk₀_id] using this

end EtaleCohomology.Families
