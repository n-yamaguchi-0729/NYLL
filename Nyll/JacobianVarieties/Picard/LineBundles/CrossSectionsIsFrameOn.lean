/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.DefEqTransformations
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring.Basic
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.JacobianVarieties.Picard.Deformation.UniqueEqAppLEAddEpsMulAppLE
public import Nyll.JacobianVarieties.Picard.Deformation.IsFrameOnMapEqOneAddEpsMulSmul

/-! Comparing frames on pairwise intersections. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle

noncomputable section

namespace FrameComparison

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {A : Type u} [CommRing A] [Algebra R A] {V : C.TwoAffineOpenCover}


variable {T T' : (Limits.pullback c (specMap R A)).Opens}
  {S S' : (Limits.pullback c (specMap R (DualNumber A))).Opens}
  {M : (Limits.pullback c (specMap R (DualNumber A))).Modules}
  {U W Z : (Limits.pullback c (specMap R (DualNumber A))).Opens}
  {a : Γ(M, U)} {b : Γ(M, W)} {d : Γ(M, Z)}

/-- The transition multiplier with constant part u and infinitesimal coefficient f. -/
def multiplier (p : (dualNumberThickening A V c).hom ⁻¹ᵁ T = S)
    (u f : Γ(Limits.pullback c (specMap R A), T)) :
    Γ(Limits.pullback c (specMap R (DualNumber A)), S) :=
  let i := ((dualNumberThickening A V c).hom.appLE T S p.ge).hom
  let e := (algebraOfHom (pullback.snd c (specMap R (DualNumber A))) S).algebraMap DualNumber.eps
  i u * (1 + e * i f)

/-- The change of frames has constant part a unit and logarithmic coefficient f. -/
def Ratio (p : (dualNumberThickening A V c).hom ⁻¹ᵁ T = S) (i : S ≤ U) (j : S ≤ W)
    (a : Γ(M, U)) (b : Γ(M, W))
    (f : Γ(Limits.pullback c (specMap R A), T)) : Prop :=
  ∃ u : Γ(Limits.pullback c (specMap R A), T),
    IsUnit u ∧ res M j b = multiplier (V := V) p u f • res M i a

theorem compare (p : (dualNumberThickening A V c).hom ⁻¹ᵁ T = S) (ht : IsAffineOpen T)
    (i : S ≤ U) (j : S ≤ W)
    (ha : Scheme.Modules.IsFrameOn a U) (hb : Scheme.Modules.IsFrameOn b W) :
    ∃ f, Ratio (V := V) p i j a b f := by
  obtain ⟨r, h⟩ := infinitesimal_open c A V ht p
  obtain ⟨v, hv, eq⟩ := ((ha.map (homOfLE i)).mono i).exists_isUnit_smul_eq
    ((hb.map (homOfLE j)).mono j) le_rfl le_rfl
  simp only [map_le_refl] at eq
  obtain ⟨f, hf⟩ := h.factor hv
  exact ⟨f, r v, hv.map r, eq.symm.trans (congrArg (· • res M i a) hf)⟩

variable {p : (dualNumberThickening A V c).hom ⁻¹ᵁ T = S}
  {i : S ≤ U} {j : S ≤ W} {l : S ≤ Z} {f g : Γ(Limits.pullback c (specMap R A), T)}

theorem Ratio.restrict (h : Ratio (V := V) p i j a b f)
    (q : (dualNumberThickening A V c).hom ⁻¹ᵁ T' = S') (m : T' ≤ T) (n : S' ≤ S) :
    Ratio (V := V) q (n.trans i) (n.trans j) a b (rO m f) := by
  obtain ⟨u, hu, eq⟩ := h
  let π := (dualNumberThickening A V c).hom
  let Y := Limits.pullback c (specMap R (DualNumber A))
  let X := Limits.pullback c (specMap R A)
  let r := (Y.presheaf.map (homOfLE n).op).hom
  have natural (x : Γ(X, T)) :
      r ((π.appLE T S p.ge).hom x) = (π.appLE T' S' q.ge).hom (rO m x) := by
    have eq' : π.appLE T S p.ge ≫ Y.presheaf.map (homOfLE n).op =
        X.presheaf.map (homOfLE m).op ≫ π.appLE T' S' q.ge := by
      rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    exact ConcreteCategory.congr_hom eq' x
  have pull : r (multiplier (V := V) p u f) = multiplier (V := V) q (rO m u) (rO m f) := by
    dsimp only [multiplier]
    let := algebraOfHom (pullback.snd c (specMap R (DualNumber A))) S
    let := algebraOfHom (pullback.snd c (specMap R (DualNumber A))) S'
    have param : r ((algebraOfHom (pullback.snd c (specMap R (DualNumber A))) S).algebraMap
        DualNumber.eps) = (algebraOfHom (pullback.snd c (specMap R (DualNumber A))) S').algebraMap
          DualNumber.eps :=
      (restrictAlgHom (pullback.snd c (specMap R (DualNumber A))) n).commutes DualNumber.eps
    rw [map_mul, map_add, map_one, map_mul, natural, natural, param]
  refine ⟨rO m u, hu.map ((Limits.pullback c (specMap R A)).presheaf.map (homOfLE m).op).hom, ?_⟩
  rw [← res_res M j n, eq, res_smul, res_res, ← pull]

private theorem principal_mul {B D : Type u} [CommRing B] [CommRing D] (i : B →+* D)
    (d : D) (sq : d * d = 0) (x y : B) :
    (1 + d * i x) * (1 + d * i y) = 1 + d * i (x + y) := by
  rw [map_add, mul_add, mul_one, add_mul, one_mul, mul_mul_mul_comm d _ d, sq, zero_mul,
    add_zero, add_assoc, mul_add]

theorem Ratio.compose (h : Ratio (V := V) p i j a b f) (k : Ratio (V := V) p j l b d g)
    (ht : IsAffineOpen T) : Ratio (V := V) p i l a d (g + f) := by
  obtain ⟨u, hu, h₁⟩ := h
  obtain ⟨v, hv, h₂⟩ := k
  obtain ⟨r, H⟩ := infinitesimal_open c A V ht p
  refine ⟨v * u, hv.mul hu, ?_⟩
  rw [h₂, h₁, smul_smul]
  apply congrArg (· • res M i a)
  dsimp only [multiplier]
  rw [mul_mul_mul_comm, ← map_mul, principal_mul _ _ H.square]

theorem Ratio.unique (h : Ratio (V := V) p i j a b f) (k : Ratio (V := V) p i j a b g)
    (ht : IsAffineOpen T) (ha : Scheme.Modules.IsFrameOn a U) : f = g := by
  obtain ⟨u, hu, h₁⟩ := h
  obtain ⟨v, _, h₂⟩ := k
  obtain ⟨r, H⟩ := infinitesimal_open c A V ht p
  have same : multiplier (V := V) p u f = multiplier (V := V) p v g :=
    (ha i i).1 (h₁.symm.trans h₂)
  have reduced (x t : Γ(Limits.pullback c (specMap R A), T)) :
      r (multiplier (V := V) p x t) = x := by
    dsimp only [multiplier]
    rw [map_mul, map_add, map_one, map_mul, H.reduce, H.left x, zero_mul, add_zero, mul_one]
  have uv := congrArg r same
  rw [reduced, reduced] at uv
  subst v
  exact H.principal_injective ((hu.map
    ((dualNumberThickening A V c).hom.appLE T S p.ge).hom).mul_left_cancel same)

theorem Ratio.normalized (p : (dualNumberThickening A V c).hom ⁻¹ᵁ T = S)
    (i : S ≤ U) (j : S ≤ W) (f : Γ(Limits.pullback c (specMap R A), T))
    (eq : res M j b =
      (1 + (algebraOfHom (pullback.snd c (specMap R (DualNumber A))) S).algebraMap DualNumber.eps *
        ((dualNumberThickening A V c).hom.appLE T S p.ge).hom f) • res M i a) : Ratio
          (V := V) p i j a b f := by
  refine ⟨1, isUnit_one, ?_⟩
  dsimp only [multiplier]
  rw [map_one, one_mul]
  exact eq

theorem inter (p : (dualNumberThickening A V c).hom ⁻¹ᵁ T = S)
    (q : (dualNumberThickening A V c).hom ⁻¹ᵁ T' = S') :
    (dualNumberThickening A V c).hom ⁻¹ᵁ (T ⊓ T') = S ⊓ S' :=
  congrArg₂ (· ⊓ ·) p q

end FrameComparison

open FrameComparison (Ratio)

theorem exists_crossSections_of_isFrameOn_of_map_eq_oneAddEpsMul_smul
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (A : Type u) [CommRing A] [Algebra R A]
    [IsSeparated (pullback.snd c (specMap R A))]
    (𝒲 𝒲' : C.TwoAffineOpenCover)
    (N : (Limits.pullback c (specMap R (DualNumber A))).Modules)
    (e₀ : Γ(N, (𝒲.pullback c (DualNumber A)).U0)) (e₁ : Γ(N, (𝒲.pullback c (DualNumber A)).U1))
    (g : ((𝒲.pullback c A).cover (pullback.snd c (specMap R A))).A01)
    (h₀ : Scheme.Modules.IsFrameOn e₀ (𝒲.pullback c (DualNumber A)).U0)
    (h₁ : Scheme.Modules.IsFrameOn e₁ (𝒲.pullback c (DualNumber A)).U1)
    (hg : N.presheaf.map (homOfLE inf_le_right).op e₁ =
      (show Γ(Limits.pullback c (specMap R (DualNumber A)),
          (𝒲.pullback c (DualNumber A)).U0 ⊓ (𝒲.pullback c (DualNumber A)).U1) from oneAddEpsMul A
            𝒲 c g) •
        N.presheaf.map (homOfLE inf_le_left).op e₀)
    (e₀' : Γ(N, (𝒲'.pullback c (DualNumber A)).U0)) (e₁' : Γ(N, (𝒲'.pullback c (DualNumber A)).U1))
    (g' : ((𝒲'.pullback c A).cover (pullback.snd c (specMap R A))).A01)
    (h₀' : Scheme.Modules.IsFrameOn e₀' (𝒲'.pullback c (DualNumber A)).U0)
    (h₁' : Scheme.Modules.IsFrameOn e₁' (𝒲'.pullback c (DualNumber A)).U1)
    (hg' : N.presheaf.map (homOfLE inf_le_right).op e₁' =
      (show Γ(Limits.pullback c (specMap R (DualNumber A)),
          (𝒲'.pullback c (DualNumber A)).U0 ⊓ (𝒲'.pullback c (DualNumber A)).U1) from oneAddEpsMul
            A 𝒲' c g') •
        N.presheaf.map (homOfLE inf_le_left).op e₀') :
    let X' := Limits.pullback c (specMap R A)
    let W0 := (𝒲.pullback c A).U0
    let W1 := (𝒲.pullback c A).U1
    let V0 := (𝒲'.pullback c A).U0
    let V1 := (𝒲'.pullback c A).U1
    ∃ (g00 : Γ(X', W0 ⊓ V0)) (g01 : Γ(X', W0 ⊓ V1)) (g10 : Γ(X', W1 ⊓ V0)) (g11 : Γ(X', W1 ⊓ V1)),
      (X'.presheaf.map (homOfLE (inf_le_inf_right V0 inf_le_left  : (W0 ⊓ W1) ⊓ V0 ≤ W0 ⊓
        V0)).op).hom g00
        = (X'.presheaf.map (homOfLE (inf_le_inf_right V0 inf_le_right : (W0 ⊓ W1) ⊓ V0 ≤ W1 ⊓
          V0)).op).hom g10
          + (X'.presheaf.map (homOfLE (inf_le_left : (W0 ⊓ W1) ⊓ V0 ≤ W0 ⊓ W1)).op).hom g ∧
      (X'.presheaf.map (homOfLE (inf_le_inf_right V1 inf_le_left  : (W0 ⊓ W1) ⊓ V1 ≤ W0 ⊓
        V1)).op).hom g01
        = (X'.presheaf.map (homOfLE (inf_le_inf_right V1 inf_le_right : (W0 ⊓ W1) ⊓ V1 ≤ W1 ⊓
          V1)).op).hom g11
          + (X'.presheaf.map (homOfLE (inf_le_left : (W0 ⊓ W1) ⊓ V1 ≤ W0 ⊓ W1)).op).hom g ∧
      (X'.presheaf.map (homOfLE (inf_le_inf_left W0 inf_le_right : W0 ⊓ (V0 ⊓ V1) ≤ W0 ⊓
        V1)).op).hom g01
        = (X'.presheaf.map (homOfLE (inf_le_inf_left W0 inf_le_left  : W0 ⊓ (V0 ⊓ V1) ≤ W0 ⊓
          V0)).op).hom g00
          + (X'.presheaf.map (homOfLE (inf_le_right : W0 ⊓ (V0 ⊓ V1) ≤ V0 ⊓ V1)).op).hom g' ∧
      (X'.presheaf.map (homOfLE (inf_le_inf_left W1 inf_le_right : W1 ⊓ (V0 ⊓ V1) ≤ W1 ⊓
        V1)).op).hom g11
        = (X'.presheaf.map (homOfLE (inf_le_inf_left W1 inf_le_left  : W1 ⊓ (V0 ⊓ V1) ≤ W1 ⊓
          V0)).op).hom g10
          + (X'.presheaf.map (homOfLE (inf_le_right : W1 ⊓ (V0 ⊓ V1) ≤ V0 ⊓ V1)).op).hom g' := by
  intro X W0 W1 V0 V1
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (pullback.snd c (specMap R A))]
    infer_instance
  let U := 𝒲.pullback c (DualNumber A)
  let U' := 𝒲'.pullback c (DualNumber A)
  let π := (dualNumberThickening A 𝒲 c).hom
  have a : π ⁻¹ᵁ W0 = U.U0 := baseChangeSnd_preimage_U0 𝒲 c _
  have b : π ⁻¹ᵁ W1 = U.U1 := baseChangeSnd_preimage_U1 𝒲 c _
  have d : π ⁻¹ᵁ V0 = U'.U0 := baseChangeSnd_preimage_U0 𝒲' c _
  have e : π ⁻¹ᵁ V1 = U'.U1 := baseChangeSnd_preimage_U1 𝒲' c _
  have aw := (𝒲.pullback c A).isAffineOpen_U0
  have bw := (𝒲.pullback c A).isAffineOpen_U1
  have dv := (𝒲'.pullback c A).isAffineOpen_U0
  have ev := (𝒲'.pullback c A).isAffineOpen_U1
  have left := FrameComparison.inter (V := 𝒲) a b
  have right := FrameComparison.inter (V := 𝒲) d e
  have h := Ratio.normalized (V := 𝒲) (M := N) (a := e₀) (b := e₁)
    left inf_le_left inf_le_right g hg
  have h' := Ratio.normalized (V := 𝒲) (M := N) (a := e₀') (b := e₁')
    right inf_le_left inf_le_right g' hg'
  obtain ⟨t00, r00⟩ := FrameComparison.compare (V := 𝒲)
    (FrameComparison.inter (V := 𝒲) a d) (aw.inf dv) inf_le_left inf_le_right h₀ h₀'
  obtain ⟨t01, r01⟩ := FrameComparison.compare (V := 𝒲)
    (FrameComparison.inter (V := 𝒲) a e) (aw.inf ev) inf_le_left inf_le_right h₀ h₁'
  obtain ⟨t10, r10⟩ := FrameComparison.compare (V := 𝒲)
    (FrameComparison.inter (V := 𝒲) b d) (bw.inf dv) inf_le_left inf_le_right h₁ h₀'
  obtain ⟨t11, r11⟩ := FrameComparison.compare (V := 𝒲)
    (FrameComparison.inter (V := 𝒲) b e) (bw.inf ev) inf_le_left inf_le_right h₁ h₁'
  refine ⟨t00, t01, t10, t11, ?_, ?_, ?_, ?_⟩
  · have q := FrameComparison.inter (V := 𝒲) left d
    have aff := (aw.inf bw).inf dv
    have x := r00.restrict q (inf_le_inf_right V0 inf_le_left)
      (inf_le_inf_right U'.U0 inf_le_left)
    have y := r10.restrict q (inf_le_inf_right V0 inf_le_right)
      (inf_le_inf_right U'.U0 inf_le_right)
    exact x.unique ((h.restrict q inf_le_left inf_le_left).compose y aff) aff h₀
  · have q := FrameComparison.inter (V := 𝒲) left e
    have aff := (aw.inf bw).inf ev
    have x := r01.restrict q (inf_le_inf_right V1 inf_le_left)
      (inf_le_inf_right U'.U1 inf_le_left)
    have y := r11.restrict q (inf_le_inf_right V1 inf_le_right)
      (inf_le_inf_right U'.U1 inf_le_right)
    exact x.unique ((h.restrict q inf_le_left inf_le_left).compose y aff) aff h₀
  · have q := FrameComparison.inter (V := 𝒲) a right
    have aff := aw.inf (dv.inf ev)
    have x := r00.restrict q (inf_le_inf_left W0 inf_le_left)
      (inf_le_inf_left U.U0 inf_le_left)
    have y := r01.restrict q (inf_le_inf_left W0 inf_le_right)
      (inf_le_inf_left U.U0 inf_le_right)
    exact (y.unique (x.compose (h'.restrict q inf_le_right inf_le_right) aff) aff h₀).trans
      (add_comm _ _)
  · have q := FrameComparison.inter (V := 𝒲) b right
    have aff := bw.inf (dv.inf ev)
    have x := r10.restrict q (inf_le_inf_left W1 inf_le_left)
      (inf_le_inf_left U.U1 inf_le_left)
    have y := r11.restrict q (inf_le_inf_left W1 inf_le_right)
      (inf_le_inf_left U.U1 inf_le_right)
    exact (y.unique (x.compose (h'.restrict q inf_le_right inf_le_right) aff) aff h₁).trans
      (add_comm _ _)

end

end AlgebraicGeometry.RelPicard
