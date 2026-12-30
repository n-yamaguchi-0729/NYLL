/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Pushout
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.QuasiIso
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst

/-!
# Simplicial excision squares

Simplicial chains preserve colimits, since in each degree they are
coproducts of copies of the coefficient object indexed by simplices.
A comparison from a simplicial pushout to any commutative square
therefore tests excision on integral chains.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial

universe u v s w t

namespace EtaleHomotopy.Excision

open Subdivision

/-- Simplicial chains preserve every colimit that exists pointwise in the
universe of simplices. -/
theorem chains_preserve_colimits (J : Type t) [Category.{w} J] [HasColimitsOfShape J (Type u)]
    {C : Type s} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C] (R : C) :
    PreservesColimitsOfShape J ((SSet.chainComplexFunctor.{u} C).obj R) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n ↦
    inferInstanceAs (PreservesColimitsOfShape J
      ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌) ⋙ sigmaConst.obj R))

/-- Integral simplicial chains. -/
abbrev integralChains : SSet.{u} ⥤ ChainComplex AddCommGrpCat.{u} ℕ :=
  (SSet.chainComplexFunctor _).obj integral.{u}

/-- The chain map of a simplicial inclusion is a monomorphism. -/
theorem mono_integralChains_map {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono (integralChains.map f) :=
  mono_of_mono_f _ (mono_chains_f f integral.{u})

variable {A B D P A' B' D' P' : SSet.{u}}
  {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}
  {t' : A' ⟶ B'} {l' : A' ⟶ D'} {r' : B' ⟶ P'} {b' : D' ⟶ P'}

/-- A commutative square of simplicial sets satisfying excision on integral chains. -/
def IntegralExcision (sq : CommSq t l r b) : Prop :=
  Excisive (sq.map integralChains)

/-- Given a map from a simplicial pushout along a monomorphism to a
commutative square, the fourth map induces an isomorphism on integral
homology exactly when the target square satisfies excision, provided
the other three maps already induce isomorphisms. -/
theorem quasiIso_iff_integralExcision [Mono t] [Mono t'] (sq : IsPushout t l r b)
    (sq' : CommSq t' l' r' b') (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') (k : P ⟶ P')
    (ht : f ≫ t' = t ≫ g) (hl : f ≫ l' = l ≫ h)
    (hr : g ≫ r' = r ≫ k) (hb : h ≫ b' = b ≫ k)
    (hf : QuasiIso (integralChains.map f)) (hg : QuasiIso (integralChains.map g))
    (hh : QuasiIso (integralChains.map h)) :
    QuasiIso (integralChains.map k) ↔ IntegralExcision sq' := by
  have : PreservesColimitsOfShape WalkingSpan integralChains.{u} :=
    chains_preserve_colimits _ _
  have := mono_integralChains_map t
  have := mono_integralChains_map t'
  exact quasiIso_iff_excisive (sq.map integralChains) (sq'.map integralChains)
    (integralChains.map f) (integralChains.map g) (integralChains.map h) (integralChains.map k)
    (by rw [← Functor.map_comp, ht, Functor.map_comp])
    (by rw [← Functor.map_comp, hl, Functor.map_comp])
    (by rw [← Functor.map_comp, hr, Functor.map_comp])
    (by rw [← Functor.map_comp, hb, Functor.map_comp]) hf hg hh

end EtaleHomotopy.Excision
