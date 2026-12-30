/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.AlgebraicEquivalenceBaseChange
public import Nyll.JacobianVarieties.Picard.PullbackIsoPullbackUnit
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricallyConnectedBijectiveAlgebraMapSections
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle

/-! Descent of algebraic equivalence from geometric fibres. -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra AlgebraicGeometry

namespace AlgebraicGeometry.RelPicard

/-- If the first projection lands in the chosen open, the same fibre represents the
pullback of the restricted morphism. -/
theorem smoothFibreInOpen
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (hU : Set.range (pullback.fst c x).base ⊆ (U : Set C)) :
    SmoothOfRelativeDimension 1 (pullback.snd c x) := by
  have sub : Set.range (pullback.fst c x) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact hU
  let a := IsOpenImmersion.lift U.ι (pullback.fst c x) sub
  have ha : a ≫ U.ι = pullback.fst c x := IsOpenImmersion.lift_fac _ _ _
  have sq : IsPullback a (pullback.snd c x) (U.ι ≫ c) x := by
    refine IsPullback.mk' ?_ ?_ ?_
    · rw [← Category.assoc, ha, pullback.condition]
    · intro Z u v h k
      refine pullback.hom_ext ?_ k
      rw [← ha, ← Category.assoc, h, Category.assoc]
    · intro Z u v h
      refine ⟨pullback.lift (u ≫ U.ι) v ((Category.assoc _ _ _).trans h), ?_,
        pullback.lift_snd _ _ _⟩
      apply (cancel_mono U.ι).mp
      rw [Category.assoc, ha, pullback.lift_fst]
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) sq inferInstance

/-- The source geometric point may be singular. We only descend on the target curve. -/
theorem transferAtPoint {T X : Scheme.{u}} (π : X ⟶ T) {N : X.Modules}
    (line : Scheme.Modules.IsInvertible N)
    {k K : Type u} [Field k] [Field K] [IsAlgClosed K]
    (s : Spec (.of k) ⟶ T) (t : Spec (.of K) ⟶ T)
    (same : s (IsLocalRing.closedPoint k) = t (IsLocalRing.closedPoint K))
    [IsIntegral (pullback π t)] [IsProper (pullback.snd π t)]
    [SmoothOfRelativeDimension 1 (pullback.snd π t)]
    (triv : IsAlgEquivZero (pullback.snd π s)
      ((Scheme.Modules.pullback (pullback.fst π s)).obj N)) :
    IsAlgEquivZero (pullback.snd π t) ((Scheme.Modules.pullback (pullback.fst π t)).obj N) := by
  obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := s) (g := t)
    (IsLocalRing.closedPoint k) (IsLocalRing.closedPoint K) same
  let P := pullback s t
  let Ω := AlgebraicClosure (P.residueField z)
  let point := Spec.map (CommRingCat.ofHom (algebraMap (P.residueField z) Ω)) ≫
    P.fromSpecResidueField z
  let a := point ≫ pullback.fst s t
  let b := point ≫ pullback.snd s t
  let : Algebra K Ω := (Spec.preimage b).hom.toAlgebra
  have eq : a ≫ s = b ≫ t := by
    exact (Category.assoc point _ _).trans ((congrArg (point ≫ ·) pullback.condition).trans
      (Category.assoc point _ _).symm)
  obtain ⟨V⟩ := SmoothProperCurve.exists_twoAffineOpenCover_of_field K (pullback.snd π t)
  refine IsAlgEquivZero.descendField (pullback.snd π t) V (line.pullback (pullback.fst π t)) Ω ?_
  have hb : Scheme.TwoAffineOpenCover.specMap K Ω = b := by
    change Spec.map (CommRingCat.ofHom (Spec.preimage b).hom) = b
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  rw [hb]
  let p := pullback.fst (pullback.snd π t) b
  let q := pullback.snd (pullback.snd π t) b
  have comm : (p ≫ pullback.fst π t) ≫ π = (q ≫ a) ≫ s := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      show p ≫ pullback.snd π t = q ≫ b from pullback.condition,
      Category.assoc q b t, Category.assoc q a s, eq]
  let m := pullback.lift (p ≫ pullback.fst π t) (q ≫ a) comm
  let j := pullback.lift m q (show m ≫ pullback.snd π s = q ≫ a from pullback.lift_snd _ _ _)
  have extended := (triv.changeGroundPoint a).pullback j
    (show j ≫ pullback.snd (pullback.snd π s) a = q from pullback.lift_snd _ _ _)
  exact extended.of_iso
    ((Scheme.Modules.pullbackComp _ _).app _ ≪≫
      (Scheme.Modules.pullbackCongr (show j ≫ pullback.fst (pullback.snd π s) a = m from
        pullback.lift_fst _ _ _)).app _ ≪≫
      Stacks.Cech.pullbackSquareIso (pullback.fst π t) (pullback.fst π s) p m
        (pullback.lift_fst _ _ _) N)

theorem isAlgEquivZero_fibre_of_range_subset_singleton_of_smooth
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c] [Flat c]
    (_𝒱 : C.TwoAffineOpenCover)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A),
        ⊤)))
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hgoodU : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R)),
      Smooth (pullback.snd c x) → Set.range (pullback.fst c x).base ⊆ (U : Set C)) :
    ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t) (x : T)
      {k₁ : Type u} [Field k₁] [IsAlgClosed k₁] (s₁ : Spec (CommRingCat.of k₁) ⟶ T),
      Set.range ⇑s₁ ⊆ {x} → IsAlgEquivZero (fibreAt c t s₁) (fibreModule c t s₁ L.L) →
      ∀ {k₂ : Type u} [Field k₂] [IsAlgClosed k₂] (s₂ : Spec (CommRingCat.of k₂) ⟶ T),
      Set.range ⇑s₂ ⊆ {x} → Smooth (pullback.snd c (s₂ ≫ t)) →
      IsAlgEquivZero (fibreAt c t s₂) (fibreModule c t s₂ L.L) := by
  intro T t _ L x k₁ _ _ s₁ h₁ zero k₂ _ _ s₂ h₂ smooth
  have : GeometricallyConnected c := geometricallyConnected_of_bijective_algebraMap_sections c hH0
  have : SmoothOfRelativeDimension 1 (pullback.snd c (s₂ ≫ t)) :=
    smoothFibreInOpen c U _ (hgoodU k₂ _ smooth)
  let y := pullback.snd (pullback.snd c t) s₂
  have : SmoothOfRelativeDimension 1 y := by
    change SmoothOfRelativeDimension 1 (fibreAt c t s₂)
    rw [← fibreIso_hom_snd c t s₂ (s₂ ≫ t) rfl]
    exact smoothOfRelativeDimension_comp 0 1 (fibreIso c t s₂ (s₂ ≫ t) rfl).hom
      (pullback.snd c (s₂ ≫ t))
  have : ConnectedSpace ↥(pullback (pullback.snd c t) s₂) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := y)
  have : Smooth y := SmoothOfRelativeDimension.smooth 1 y
  have : IsIntegral (pullback (pullback.snd c t) s₂) :=
    isIntegral_of_smooth_of_preconnectedSpace y
  have e₁ : s₁ (IsLocalRing.closedPoint k₁) = x := h₁ ⟨_, rfl⟩
  have e₂ : s₂ (IsLocalRing.closedPoint k₂) = x := h₂ ⟨_, rfl⟩
  exact transferAtPoint (pullback.snd c t) L.isInvertible s₁ s₂ (e₁.trans e₂.symm) zero

end AlgebraicGeometry.RelPicard
