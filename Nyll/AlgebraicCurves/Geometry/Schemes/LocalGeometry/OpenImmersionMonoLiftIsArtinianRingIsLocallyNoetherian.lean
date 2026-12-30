/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic
import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting

/-! # Open immersions from Artinian lifting for monomorphisms -/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry
/-- A monomorphism locally of finite presentation is open if it has the indicated
Artinian lifting property over a locally Noetherian base. -/
theorem isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocallyNoetherian
    {X M : Scheme.{u}} [IsLocallyNoetherian X] (ϖ : M ⟶ X) [LocallyOfFinitePresentation ϖ] [Mono ϖ]
    (h : ∀ (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
      [CommRing T] [Nontrivial T] (p : T' →+* T), Function.Surjective p → RingHom.ker p *
        maximalIdeal T' = ⊥ →
      ∀ (s : Spec (CommRingCat.of T') ⟶ X) (m : Spec (CommRingCat.of T) ⟶ M),
        m ≫ ϖ = Spec.map (CommRingCat.ofHom p) ≫ s →
        ∃ m' : Spec (CommRingCat.of T') ⟶ M, m' ≫ ϖ = s ∧ Spec.map (CommRingCat.ofHom p) ≫ m' = m) :
    IsOpenImmersion ϖ := by
  have hLift (x : M) : InfinitesimalLifting.LiftsAgainstSmallExtension ϖ x := by
    intro B' B φ hsmall _ m s hs _
    obtain ⟨hlocal, -, hartin, -, hsurj, hlength⟩ := hsmall
    have : IsLocalRing B' := hlocal
    have : IsArtinianRing B' := hartin
    have : IsSimpleModule B' (RingHom.ker φ.hom) := Module.length_eq_one_iff.mp hlength
    have hann : Module.annihilator B' (RingHom.ker φ.hom) = maximalIdeal B' :=
      IsLocalRing.eq_maximalIdeal IsSimpleModule.annihilator_isMaximal
    have hker : RingHom.ker φ.hom * maximalIdeal B' = ⊥ := by
      apply le_bot_iff.mp
      rw [mul_comm]
      apply Ideal.mul_le.mpr
      intro a ha b hb
      rw [Ideal.mem_bot]
      have hab :=
        Module.mem_annihilator.mp (hann.symm ▸ ha) (⟨b, hb⟩ : RingHom.ker φ.hom)
      exact congrArg Subtype.val hab
    obtain ⟨lift, hs', hm'⟩ := h B' B φ.hom hsurj hker s m hs
    exact ⟨lift, hm', hs'⟩
  have : Smooth ϖ := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    refine top_le_iff.mp fun x _ => ?_
    apply Scheme.Hom.mem_smoothLocus.mpr
    have hs : InfinitesimalLifting.SmoothAt ϖ x :=
      ((InfinitesimalLifting.infinitesimal_lifting_criterion_for_smoothness ϖ x).out 1 3).mpr
        (hLift x)
    exact InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap ϖ x hs
  exact IsOpenImmersion.of_flat_of_mono ϖ

/-- The same lifting criterion over an affine Noetherian base. -/
theorem isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocalRing
    {R : Type u} [CommRing R] [IsNoetherianRing R] {M : Scheme.{u}} (ϖ : M ⟶ Spec (CommRingCat.of
      R))
    [LocallyOfFinitePresentation ϖ] [Mono ϖ]
    (h : ∀ (T' T : Type u) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
      [CommRing T] [Nontrivial T] (p : T' →+* T), Function.Surjective p → RingHom.ker p *
        maximalIdeal T' = ⊥ →
      ∀ (s : Spec (CommRingCat.of T') ⟶ Spec (CommRingCat.of R)) (m : Spec (CommRingCat.of T) ⟶ M),
        m ≫ ϖ = Spec.map (CommRingCat.ofHom p) ≫ s →
        ∃ m' : Spec (CommRingCat.of T') ⟶ M, m' ≫ ϖ = s ∧ Spec.map (CommRingCat.ofHom p) ≫ m' = m) :
    IsOpenImmersion ϖ :=
  isOpenImmersion_of_mono_of_forall_exists_lift_of_isArtinianRing_of_isLocallyNoetherian ϖ h

end AlgebraicGeometry
