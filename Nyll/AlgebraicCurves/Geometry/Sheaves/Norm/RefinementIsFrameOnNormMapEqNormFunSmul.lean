/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.InvertibleNorm
public import Nyll.SchemeTheory.Modules.Frames.LocallyFreeBasis
public import Nyll.SchemeTheory.Modules.Norm.NormFrameTransition
import StacksFrontier.AlgebraicGeometry.Modules.BasisSectionExtension
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.BasicOpenUnionSections
import Mathlib.Tactic.Choose

/-! # Transition functions of norms on a refinement -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open NormTransition

open Stacks.AlgebraicGeometry.BasicOpenUnion (res_res)

private theorem restrictScalar {X : Scheme.{u}} {U V W : X.Opens}
    (i : V ≤ U) (j : W ≤ V) (x : Γ(X, U)) :
    X.presheaf.map (homOfLE j).op (X.presheaf.map (homOfLE i).op x) =
      X.presheaf.map (homOfLE (j.trans i)).op x := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp] ; rfl

theorem exists_refinement_isFrameOn_normModule_map_eq_normFun_smul
    {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
      [Surjective π]
    [IsIntegral X] [IsIntegral Y]
    (d : ℕ) (hd : ∀ y : Y, π.finrank y = d)
    (Nf : ∀ W : Y.Opens, Γ(X, π ⁻¹ᵁ W) → Γ(Y, W))
    (h2 : ∀ (W W' : Y.Opens) (h : W' ≤ W) (a : Γ(X, π ⁻¹ᵁ W)),
      Nf W' (X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op a) = Y.presheaf.map
        (homOfLE h).op (Nf W a))
    (h3 : ∀ (W : Y.Opens), IsAffineOpen W →
      let : Algebra Γ(Y, W) Γ(X, π ⁻¹ᵁ W) := (π.app W).hom.toAlgebra
      ∀ [Module.Free Γ(Y, W) Γ(X, π ⁻¹ᵁ W)] [Module.Finite Γ(Y, W) Γ(X, π ⁻¹ᵁ W)],
      ∀ a : Γ(X, π ⁻¹ᵁ W), Nf W a = Algebra.norm Γ(Y, W) a)
    {ι : Type u} (U : ι → Y.Opens) (L : X.Modules) (s : ∀ i, Γ(L, π ⁻¹ᵁ U i))
    (hs : ∀ i, Scheme.Modules.IsFrameOn (s i) (π ⁻¹ᵁ U i))
    (u : ∀ i j, Γ(X, π ⁻¹ᵁ (U i ⊓ U j)))
    (hu : ∀ i j, L.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π inf_le_right)).op (s j) =
      u i j • L.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π inf_le_left)).op (s i)) :
    ∃ (κ : Type u) (T : κ → Y.Opens) (r : κ → ι), (⨆ k, T k) = ⨆ i, U i ∧ (∀ k, T k ≤ U (r k)) ∧
      ∃ Ω : ∀ k, Γ(Scheme.Modules.normModule π d L, T k),
        (∀ k, Scheme.Modules.IsFrameOn (Ω k) (T k)) ∧
        ∀ (k l : κ) (hkl : T k ⊓ T l ≤ U (r k) ⊓ U (r l)),
          (Scheme.Modules.normModule π d L).presheaf.map (homOfLE inf_le_right).op (Ω l) =
            Y.presheaf.map (homOfLE hkl).op (Nf (U (r k) ⊓ U (r l)) (u (r k) (r l))) •
              (Scheme.Modules.normModule π d L).presheaf.map (homOfLE inf_le_left).op (Ω k) := by
  choose V mem e basis using ((IsInvertible.unit X).rank_pushforward π d hd).exists_basis
  let T (k : ι × Y) := U k.1 ⊓ V k.2
  have sub (k : ι × Y) : T k ≤ U k.1 := inf_le_left
  have cover : ⨆ k, T k = ⨆ i, U i := by
    refine le_antisymm (iSup_le fun k => (sub k).trans (le_iSup U k.1)) (iSup_le fun i y hy => ?_)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(i, y), hy, mem y⟩
  let t (k : ι × Y) := L.presheaf.map (homOfLE (π.preimage_mono (sub k))).op (s k.1)
  have charts (k : ι × Y) : ∃ c : Chart π d L (T k), c.s = t k ∧ IsFrameOn c.sectionOn (T k) := by
    let i : T k ≤ V k.2 := inf_le_right
    let f := fun a => (E π).presheaf.map (homOfLE i).op (e k.2 a)
    have ht : IsFrameOn (t k) (π ⁻¹ᵁ T k) :=
      ((hs k.1).map (homOfLE (π.preimage_mono (sub k)))).mono (π.preimage_mono (sub k))
    obtain ⟨C, hC⟩ := normChart π d L (T k) f (by
      intro W j
      obtain ⟨b, hb⟩ := basis k.2 W (j.trans i)
      exact ⟨b, fun a => (hb a).trans (res_res (E π) i j (e k.2 a)).symm⟩) (t k) ht
    exact ⟨C, hC⟩
  choose c eq frame using charts
  refine ⟨ι × Y, T, Prod.fst, cover, sub, fun k => (c k).sectionOn, frame, ?_⟩
  intro k l hkl
  let D := normModule π d L
  refine Stacks.Modules.sections_eq_of_basis D (W := fun A : Y.affineOpens => A.val)
    (T := T k ⊓ T l) ?_ le_rfl _ _ ?_
  · intro B _ y hy
    obtain ⟨A, aff, memA, inc⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := y) (U := B) hy
    exact ⟨⟨A, aff⟩, memA, inc⟩
  intro A i
  let j := i.trans hkl
  let a := X.presheaf.map (homOfLE (π.preimage_mono j)).op (u k.1 l.1)
  have rel : (c l).generator (i.trans inf_le_right) =
    a • (c k).generator (i.trans inf_le_left) := by
    have r := congrArg (L.presheaf.map (homOfLE (π.preimage_mono j)).op) (hu k.1 l.1)
    rw [L.map_smul, res_res, res_res] at r
    rw [Chart.generator, Chart.generator, eq, eq]
    unfold t
    rw [res_res, res_res]
    exact r
  let : Algebra Γ(Y, A.val) Γ(X, π ⁻¹ᵁ A.val) := (π.app A.val).hom.toAlgebra
  obtain ⟨b, _⟩ := (c k).basis A.val (i.trans inf_le_left)
  let B : Module.Basis (Fin d) Γ(Y, A.val) Γ(X, π ⁻¹ᵁ A.val) := b
  have : Module.Free Γ(Y, A.val) Γ(X, π ⁻¹ᵁ A.val) := Module.Free.of_basis B
  have : Module.Finite Γ(Y, A.val) Γ(X, π ⁻¹ᵁ A.val) := Module.Finite.of_basis B
  rw [D.map_smul, res_res, res_res, restrictScalar, ← h2, h3 A.val A.property]
  exact (c k).transition (c l) (i.trans inf_le_left) (i.trans inf_le_right) a rel

end AlgebraicGeometry.Scheme.Modules
