/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.AllFinite
public import Nyll.ProCGroups.ProC.Quotients.ClosedSubgroupNeighborhoods

/-!
# Descent of invariant characters of a closed kernel

A discrete-valued, continuous invariant character of a closed normal subgroup of a profinite
group factors through the kernel's actual image in a finite quotient. This gives the finite
stage used for the central extension in the recognition argument.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {D : Type v} [Group D] [TopologicalSpace D] [DiscreteTopology D]

/-- The image of a subgroup in the specified finite quotient. -/
def quotientImage (R : Subgroup G) (U : OpenNormalSubgroup G) :
    Subgroup (G ⧸ (U : Subgroup G)) := R.map (quotientProj U).toMonoidHom

/-- Normality is inherited by the image in the finite quotient. -/
instance quotientImage_normal (R : Subgroup G) [R.Normal] (U : OpenNormalSubgroup G) :
    (quotientImage R U).Normal :=
  Subgroup.Normal.map inferInstance _ (OpenNormalSubgroup.quotientProj_surjective U)

/-- The map from the subgroup to its actual image in the quotient. -/
def quotientImageHom (R : Subgroup G) (U : OpenNormalSubgroup G) :
    R →* quotientImage R U :=
  ((quotientProj U).toMonoidHom.comp R.subtype).codRestrict _ fun r => ⟨r.val, r.property, rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- The image map is surjective. -/
theorem quotientImageHom_surjective (R : Subgroup G) (U : OpenNormalSubgroup G) :
    Function.Surjective (quotientImageHom R U) := by
  rintro ⟨g, r, hr, hrg⟩
  exact ⟨⟨r, hr⟩, Subtype.ext hrg⟩

/-- The invariant character is obtained by pulling back an invariant finite-stage character. -/
theorem exists_invariant_character_on_finite_image (R : ClosedSubgroup G) [R.Normal]
    (χ : R →ₜ* D) (hχ : ∀ g : G, ∀ r : R, χ (MulAut.conjNormal g r) = χ r) :
    ∃ U : OpenNormalSubgroup G, ∃ ψ : quotientImage R U →* D,
      ψ.comp (quotientImageHom R U) = χ.toMonoidHom ∧
        ∀ g : G ⧸ (U : Subgroup G), ∀ n : quotientImage R U,
          ψ (MulAut.conjNormal g n) = ψ n := by
  let K := (OpenNormalSubgroup.ker χ).toOpenSubgroup
  obtain ⟨U, hU⟩ := exists_openNormalSubgroupInClass_inter_closedSubgroup_le
    (hasOpenNormalBasisInClass_allFinite (G := G)) R K
  let f := quotientImageHom (R : Subgroup G) U.val
  have hf : Function.Surjective f := quotientImageHom_surjective (R : Subgroup G) U.val
  have hker : f.ker ≤ χ.toMonoidHom.ker := by
    intro r hr
    have hr' : quotientProj U.val r.val = 1 := congrArg Subtype.val hr
    exact hU ((OpenNormalSubgroup.quotientProj_eq_one_iff (U := U.val)).mp hr')
  let ψ := f.liftOfSurjective hf ⟨χ.toMonoidHom, hker⟩
  have hψ : ψ.comp f = χ.toMonoidHom :=
    f.liftOfRightInverse_comp (Function.surjInv hf) (Function.rightInverse_surjInv hf)
      ⟨χ.toMonoidHom, hker⟩
  refine ⟨U.val, ψ, hψ, ?_⟩
  intro g n
  obtain ⟨g, rfl⟩ := OpenNormalSubgroup.quotientProj_surjective U.val g
  obtain ⟨r, rfl⟩ := hf n
  have hconj : MulAut.conjNormal (quotientProj U.val g) (f r) =
      f (MulAut.conjNormal g r) := rfl
  rw [hconj]
  exact (DFunLike.congr_fun hψ _).trans ((hχ g r).trans (DFunLike.congr_fun hψ r).symm)

end JannsenWingberg
