/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.IsClosedImmersionAppInjectiveAppPullbackEqReduced
public import Nyll.SchemeTheory.Gluing.CoefficientCover
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Limits

/-! # Closed unions after a change of coefficients -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
  AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.IsClosedImmersion

private theorem ker_le_of_square {X Y P Q W : Scheme.{u}}
    {a : Q ⟶ P} {p : P ⟶ X} {q : Q ⟶ Y} {i : Y ⟶ X} (sq : IsPullback a q p i)
    (d : W ⟶ P) (e : W ⟶ Y) (h : d ≫ p = e ≫ i) : a.ker ≤ d.ker := by
  have le := (sq.lift d e h).le_ker_comp a
  rwa [sq.lift_fst] at le

/-- Flat pullback of a reduced closed cover is a schematic cover, even if the
new base has nilpotents. Compute the kernel on the coproduct's open cover. -/
theorem flat_closed_cover {X Y Z P Q R : Scheme.{u}} [IsReduced X]
    {i : Y ⟶ X} {j : Z ⟶ X} [IsClosedImmersion i] [IsClosedImmersion j]
    {a : Q ⟶ P} {b : R ⟶ P} {p : P ⟶ X} [Flat p] {q : Q ⟶ Y} {r : R ⟶ Z}
    (left : IsPullback a q p i) (right : IsPullback b r p j)
    (cover : ∀ x : X, x ∈ Set.range i.base ∨ x ∈ Set.range j.base) :
    a.ker ⊓ b.ker = ⊥ := by
  let g := coprod.desc i j
  have onto : Surjective g := by
    constructor
    intro x
    rcases cover x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨(coprod.inl : Y ⟶ Y ⨿ Z) y,
        congrArg (fun k : Y ⟶ X => k y) (coprod.inl_desc i j)⟩
    · exact ⟨(coprod.inr : Z ⟶ Y ⨿ Z) z,
        congrArg (fun k : Z ⟶ X => k z) (coprod.inr_desc i j)⟩
  have dom : IsSchemeTheoreticallyDominant g := IsSchemeTheoreticallyDominant.of_isDominant g
  have qc : QuasiCompact g := by
    unfold g
    infer_instance
  have stable := IsSchemeTheoreticallyDominant.pullbackSnd g p
  let A : Bool → Scheme.{u} := Bool.rec (motive := fun _ => Scheme.{u}) Y Z
  let m : ∀ b, A b ⟶ Y ⨿ Z := Bool.rec (motive := fun b => A b ⟶ Y ⨿ Z)
    coprod.inl coprod.inr
  let 𝒰 : Scheme.OpenCover.{0} (Y ⨿ Z) := Scheme.Cover.mkOfCovers Bool A m (fun x => by
    have mem : x ∈ Set.range (coprod.inl : Y ⟶ Y ⨿ Z).base ⊔
        Set.range (coprod.inr : Z ⟶ Y ⨿ Z).base := by
      rw [(isCompl_range_inl_inr Y Z).sup_eq_top]
      trivial
    rcases mem with ⟨y, hy⟩ | ⟨z, hz⟩
    · exact ⟨false, y, hy⟩
    · exact ⟨true, z, hz⟩) (fun b => by
      cases b
      · change IsOpenImmersion (coprod.inl : Y ⟶ Y ⨿ Z)
        infer_instance
      · change IsOpenImmersion (coprod.inr : Z ⟶ Y ⨿ Z)
        infer_instance)
  apply le_bot_iff.mp
  rw [← (pullback.snd g p).ker_eq_bot, ← Scheme.Hom.iInf_ker_openCover_map_comp _
    (𝒰.pullback₁ (pullback.fst g p))]
  refine le_iInf fun k => ?_
  change Bool at k
  have comm {T : Scheme.{u}} (l : T ⟶ Y ⨿ Z) :
      (pullback.fst (pullback.fst g p) l ≫ pullback.snd g p) ≫ p =
        pullback.snd (pullback.fst g p) l ≫ (l ≫ g) := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc]
  cases k
  · refine inf_le_left.trans (ker_le_of_square left _
      (pullback.snd (pullback.fst g p) coprod.inl) ?_)
    exact (comm coprod.inl).trans (congrArg (fun v : Y ⟶ X => pullback.snd (pullback.fst g p)
      coprod.inl ≫ v) (coprod.inl_desc i j))
  · refine inf_le_right.trans (ker_le_of_square right _
      (pullback.snd (pullback.fst g p) coprod.inr) ?_)
    exact (comm coprod.inr).trans (congrArg (fun v : Z ⟶ X => pullback.snd (pullback.fst g p)
      coprod.inr ≫ v) (coprod.inr_desc i j))

end AlgebraicGeometry.IsClosedImmersion

namespace AlgebraicGeometry.RelPicard

variable {k : Type u} [Field k] {X Y₁ Y₂ Z T : Scheme.{u}}
  {x : X ⟶ Spec (.of k)} {y₁ : Y₁ ⟶ Spec (.of k)} {y₂ : Y₂ ⟶ Spec (.of k)}
  {z : Z ⟶ Spec (.of k)} (t : T ⟶ Spec (.of k))

private theorem curveChange_over (i : SchemeHomOver y₁ x) :
    curveChange i.val i.property t =
      ((Over.pullback t).map (triangleEquiv y₁ x i)).left := by
  apply pullback.hom_ext
  · exact (curveChange_to_curve _ _ _).trans
      (Scheme.Cover.overCoefficientPullback_isPullback t (triangleEquiv y₁ x i)).w.symm
  · exact (curveChange_snd _ _ _).trans (Over.w ((Over.pullback t).map (triangleEquiv y₁ x i))).symm

theorem coefficient_square (i : SchemeHomOver y₁ x) :
    IsPullback (curveChange i.val i.property t) (pullback.fst y₁ t) (pullback.fst x t) i.val := by
  rw [curveChange_over t i]
  exact Scheme.Cover.overCoefficientPullback_isPullback t (triangleEquiv y₁ x i)

theorem closed_curveChange (f : Y₁ ⟶ X) (h : f ≫ x = y₁) [IsClosedImmersion f] :
    IsClosedImmersion (curveChange f h t) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (coefficient_square t (x := x) (y₁ := y₁) ⟨f, h⟩).flip inferInstance

theorem intersection_curveChange (i : SchemeHomOver y₁ x) (j : SchemeHomOver y₂ x)
    (a : SchemeHomOver z y₁) (b : SchemeHomOver z y₂) (sq : IsPullback a.val b.val i.val j.val) :
    IsPullback (curveChange a.val a.property t) (curveChange b.val b.property t)
      (curveChange i.val i.property t) (curveChange j.val j.property t) := by
  rw [curveChange_over t a, curveChange_over t b, curveChange_over t i, curveChange_over t j]
  exact Scheme.Cover.overCoefficientPullback_map_isPullback t (triangleEquiv z y₁ a)
    (triangleEquiv z y₂ b) (triangleEquiv y₁ x i) (triangleEquiv y₂ x j) sq

end AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.IsClosedImmersion

attribute [local instance] closed_curveChange

theorem app_curveChange_injective_and_exists_of_app_eq_of_isReduced
    {k : Type u} [Field k] {X Y₁ Y₂ Z : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k)) (hXred :
      IsReduced X)
    (y₁ : Y₁ ⟶ Spec (CommRingCat.of k)) (y₂ : Y₂ ⟶ Spec (CommRingCat.of k)) (z : Z ⟶ Spec
      (CommRingCat.of k))
    (i₁ : SchemeHomOver y₁ x)
      (i₂ : SchemeHomOver y₂ x) [IsClosedImmersion i₁.val] [IsClosedImmersion
      i₂.val]
    (hjs : ∀ p : X, p ∈ Set.range i₁.val.base ∨ p ∈ Set.range i₂.val.base)
    (j₁ : SchemeHomOver z y₁) (j₂ : SchemeHomOver z y₂)
      (hZ : IsPullback j₁.val j₂.val i₁.val i₂.val)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (hsq : curveChange j₁.val j₁.property t ≫ curveChange i₁.val i₁.property t =
      curveChange j₂.val j₂.property t ≫
      curveChange i₂.val i₂.property t)
    (U : (Limits.pullback x t).Opens) :
    Function.Injective (fun f : Γ(Limits.pullback x t, U) =>
      ((curveChange i₁.val i₁.property t).app U f, (curveChange i₂.val i₂.property t).app U f)) ∧
      ∀ (g₁ : Γ(Limits.pullback y₁ t, (curveChange i₁.val i₁.property t) ⁻¹ᵁ U))
        (g₂ : Γ(Limits.pullback y₂ t, (curveChange i₂.val i₂.property t) ⁻¹ᵁ U)),
        (Limits.pullback z t).presheaf.map
            (eqToHom (show (curveChange j₂.val j₂.property t) ⁻¹ᵁ
              ((curveChange i₂.val i₂.property t) ⁻¹ᵁ U) =
                (curveChange j₁.val j₁.property t) ⁻¹ᵁ ((curveChange i₁.val i₁.property t) ⁻¹ᵁ U) by
              rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hsq])).op
          ((curveChange j₁.val j₁.property t).app ((curveChange i₁.val i₁.property t) ⁻¹ᵁ U) g₁) =
          (curveChange j₂.val j₂.property t).app ((curveChange i₂.val i₂.property t) ⁻¹ᵁ U) g₂ →
        ∃ f : Γ(Limits.pullback x t, U),
          (curveChange i₁.val i₁.property t).app U f = g₁ ∧
            (curveChange i₂.val i₂.property t).app U f = g₂ := by
  have cart := intersection_curveChange t i₁ i₂ j₁ j₂ hZ
  exact app_injective_and_exists_of_app_pullback_eq_of_ker_inf _ _ cart
    (flat_closed_cover (coefficient_square t i₁) (coefficient_square t i₂) hjs) U

end AlgebraicGeometry.IsClosedImmersion
