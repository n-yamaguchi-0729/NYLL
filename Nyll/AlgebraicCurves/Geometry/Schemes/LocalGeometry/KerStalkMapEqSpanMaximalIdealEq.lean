/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.LocalGeometry.AlgHomRetractionStalkKerLeSpanSupSq

/-! # The maximal ideal along a smooth section

Under a split local surjection the inverse image of the base maximal
ideal is the sum of its extension along the splitting and the kernel.
-/

public section
open CategoryTheory IsLocalRing NeronModelInfra
universe u

namespace AlgebraicGeometry

theorem maximalIdeal_of_split_algebra {A S : Type u} [CommRing A] [IsLocalRing A]
    [CommRing S] [IsLocalRing S] [Algebra A S] (π : S →ₐ[A] A) :
    maximalIdeal S = RingHom.ker π.toRingHom ⊔ (maximalIdeal A).map (algebraMap A S) := by
  have onto : Function.Surjective π.toRingHom := fun a => ⟨algebraMap A S a, π.commutes a⟩
  have : IsLocalHom π.toRingHom := IsLocalHom.of_surjective _ onto
  let J := (maximalIdeal A).map (algebraMap A S)
  have image : J.map π.toRingHom = maximalIdeal A := by
    unfold J
    rw [Ideal.map_map, show π.toRingHom.comp (algebraMap A S) = RingHom.id A from
      RingHom.ext (fun a => π.commutes a), Ideal.map_id]
  exact (maximalIdeal_comap π.toRingHom).symm.trans
    ((congrArg (Ideal.comap π.toRingHom) image.symm).trans
      ((Ideal.comap_map_of_surjective _ onto J).trans (sup_comm _ _)))

theorem exists_ker_stalkMap_eq_span_and_maximalIdeal_eq_of_section_of_smoothOfRelativeDimension_one
    {A : Type u} [CommRing A] [IsLocalRing A] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of A))
    [SmoothOfRelativeDimension 1 c]
    (σ : Spec (CommRingCat.of A) ⟶ X) (hσ : σ ≫ c = 𝟙 _) :
    ∃ t : X.presheaf.stalk (σ.base (closedPoint A)),
      RingHom.ker (Scheme.Hom.stalkMap σ (closedPoint A)).hom = Ideal.span {t} ∧
      maximalIdeal (X.presheaf.stalk (σ.base (closedPoint A))) =
        Ideal.span {t} ⊔ (maximalIdeal A).map ((X.presheaf.germ ⊤ (σ.base (closedPoint A))
          trivial).hom.comp
          (c.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)) := by
  let := stalkAlgebra c (σ (closedPoint A))
  obtain ⟨t, ht⟩ := principal_stalk_kernel_of_section c σ hσ
  obtain ⟨π, ker⟩ := stalk_section_retraction c σ hσ
  refine ⟨t, ht, ?_⟩
  have decomposition := maximalIdeal_of_split_algebra π
  rw [ker, ht] at decomposition
  exact decomposition

end AlgebraicGeometry
