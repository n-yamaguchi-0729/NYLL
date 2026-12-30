/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver

/-! # The inverse image of a chart morphism

Restriction in the slice supplies the underlying morphism. The first
projection of its cartesian square transports both chart inequalities.
-/

@[expose] public noncomputable section

universe u
open CategoryTheory NeronModelInfra

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

/-- The inverse image of the two affine opens. -/
abbrev preimage (𝒱 : X.TwoAffineOpenCover) (g : Y ⟶ X) [IsAffineHom g] :=
  𝒱.inverseImage g

section
variable (𝒱 : X.TwoAffineOpenCover) (g : Y ⟶ X) [IsAffineHom g]

@[simp] theorem preimage_U0 : (𝒱.preimage g).U0 = g ⁻¹ᵁ 𝒱.U0 := rfl
@[simp] theorem preimage_U1 : (𝒱.preimage g).U1 = g ⁻¹ᵁ 𝒱.U1 := rfl

theorem pullback_eq_preimage (c : X ⟶ Spec (.of R)) (A : Type u) [CommRing A] [Algebra R A] :
    𝒱.pullback c A =
      @preimage _ _ 𝒱 (Limits.pullback.fst c (specMap R A)) (isAffineHom_fst c A) := rfl
end

namespace HomOver

section
variable {τ : R →+* S} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
  (c' : Y ⟶ Spec (.of S)) (g : Y ⟶ X) [IsAffineHom g]

/-- The morphism of covers from the inverse image cover. -/
def ofPreimage (hg : g ≫ c = c' ≫ Spec.map (CommRingCat.ofHom τ)) :
    HomOver τ 𝒱 c (𝒱.preimage g) c' := ⟨g, hg, le_rfl, le_rfl⟩

@[simp] theorem ofPreimage_hom (hg : g ≫ c = c' ≫ Spec.map (CommRingCat.ofHom τ)) :
    (ofPreimage 𝒱 c c' g hg).hom = g := rfl
end

variable {𝒱 : X.TwoAffineOpenCover} {𝒲 : Y.TwoAffineOpenCover}
  {c : X ⟶ Spec (.of R)} {c' : Y ⟶ Spec (.of R)} (f : HomOver (RingHom.id R) 𝒱 c 𝒲 c')

/-- The underlying morphism over the common base. -/
def triangle : SchemeHomOver c' c :=
  ⟨f.hom, f.comm.trans (by
    change c' ≫ Spec.map (𝟙 _) = c'
    rw [Spec.map_id, Category.comp_id])⟩

section
variable (A : Type u) [CommRing A] [Algebra R A]

theorem restrict_chart {U : X.Opens} {V : Y.Opens} (h : V ≤ f.hom ⁻¹ᵁ U) :
    Limits.pullback.fst c' (specMap R A) ⁻¹ᵁ V ≤
      (fibreRestrictAlong (specMap R A) c c' f.triangle).val ⁻¹ᵁ
        (Limits.pullback.fst c (specMap R A) ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, fibreRestrictAlong_coe_comp_fst, Scheme.Hom.comp_preimage]
  exact Scheme.Hom.preimage_mono _ h

/-- Base change of a morphism of two-open covers. -/
def pullback :
    HomOver (RingHom.id A) (𝒱.pullback c A) (Limits.pullback.snd c (specMap R A))
      (𝒲.pullback c' A) (Limits.pullback.snd c' (specMap R A)) where
  hom := (fibreRestrictAlong (specMap R A) c c' f.triangle).val
  comm := (fibreRestrictAlong (specMap R A) c c' f.triangle).property.trans (by
    change Limits.pullback.snd c' (specMap R A) = Limits.pullback.snd c' (specMap R A) ≫
      Spec.map (𝟙 _)
    rw [Spec.map_id, Category.comp_id])
  U0_le := f.restrict_chart A f.U0_le
  U1_le := f.restrict_chart A f.U1_le

theorem pullback_hom :
    (f.pullback A).hom ≫ Limits.pullback.fst c (specMap R A) =
      Limits.pullback.fst c' (specMap R A) ≫ f.hom :=
  fibreRestrictAlong_coe_comp_fst _ _ _ f.triangle
end

theorem pullback_hom_comp_stage_hom {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (g : A →ₐ[R] B) :
    (f.pullback B).hom ≫ (stage 𝒱 c g).hom = (stage 𝒲 c' g).hom ≫ (f.pullback A).hom := by
  apply Limits.pullback.hom_ext <;>
    simp only [pullback, stage, RelPicard.baseChangeSnd, Category.assoc,
      Limits.pullback.lift_fst, Limits.pullback.lift_snd,
      fibreRestrictAlong_coe_comp_fst, fibreRestrictAlong_coe_comp_snd,
      fibreRestrictAlong_coe_comp_snd_assoc,
      Limits.pullback.lift_fst_assoc, Category.comp_id]

end HomOver
end AlgebraicGeometry.Scheme.TwoAffineOpenCover
