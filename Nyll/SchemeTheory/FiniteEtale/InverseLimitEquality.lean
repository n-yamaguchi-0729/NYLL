/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Filtered.Basic
import StacksFrontier.AlgebraicGeometry.Limits.FinitePresentationDescent
public import Nyll.SchemeTheory.FiniteEtale.Basic

/-!
# Eventual equality of native finite-etale morphisms

Equality after pullback to the actual inverse limit is detected by a genuine
later stage. The maps in the conclusion are the native finite-etale pullback
maps, so the result applies directly to inverse and cocycle equations.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.FiniteEtale

/-- Two morphisms of finite-etale covers whose native pullbacks to the limit
agree have equal native pullbacks at a later original stage. -/
theorem exists_inverse_limit_stage_map_eq
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i : I, CompactSpace (D.obj i)]
    (i : I) {A B : FiniteEtale (D.obj i)} (a b : A ⟶ B)
    (hab : (FiniteEtale.pullback (c.π.app i)).map a =
      (FiniteEtale.pullback (c.π.app i)).map b) :
    ∃ (j : I) (hji : j ⟶ i),
      (FiniteEtale.pullback (D.map hji)).map a =
        (FiniteEtale.pullback (D.map hji)).map b := by
  let F := FiniteEtale.forget (D.obj i)
  have : IsFiniteEtale (F.obj A).hom := A.prop
  have : IsFiniteEtale (F.obj B).hom := B.prop
  have h : (Over.pullback (c.π.app i)).map (F.map a) =
      (Over.pullback (c.π.app i)).map (F.map b) :=
    congrArg (FiniteEtale.forget c.pt).map hab
  obtain ⟨j, hji, hj⟩ :=
    Scheme.eventually_eq_of_baseChange_eq_of_locallyOfFiniteType D c hc i
      (F.obj A) (F.obj B) inferInstance inferInstance (F.map a) (F.map b) h
  refine ⟨j, hji, ?_⟩
  apply (FiniteEtale.forget (D.obj j)).map_injective
  exact hj

/-- Transport a stage equation across the natural comparison between
a single pullback and two successive pullbacks. -/
theorem map_eq_of_comparison
    {C₀ C₁ : Type*} [Category* C₀] [Category* C₁]
    {F G : C₀ ⥤ C₁} (e : F ≅ G) {A B : C₀} (a b : A ⟶ B)
    (h : G.map a = G.map b) : F.map a = F.map b := by
  apply (cancel_mono (e.hom.app B)).mp
  rw [e.hom.naturality, e.hom.naturality, h]

end AlgebraicGeometry.FiniteEtale
