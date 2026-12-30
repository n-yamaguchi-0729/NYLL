/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.PointedCylinder

/-!
# Strict representatives along a simplicial monomorphism

Given a pointed map out of a subobject and an extension of its pointed
homotopy class to a Kan target, lift each homotopy in the zigzag.
The resulting representative extends the specified map on the nose.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

open PointedSSet

variable {A B K : PointedSSet.{u}} (i : A ⟶ B) [Mono i.right] [SSet.KanComplex K.right]
  (b : quotient.obj B ⟶ quotient.obj K)

private theorem extend_step {u v : A ⟶ K} (H : A.right ⊗ Δ[1] ⟶ K.right)
    (h : A.hom ▷ Δ[1] ≫ H = fst Δ[0] Δ[1] ≫ K.hom) (j k : Fin 2)
    (hj : endpoint A.right j ≫ H = u.right) (hk : endpoint A.right k ≫ H = v.right)
    (hu : ∃ a : B ⟶ K, i ≫ a = u ∧ quotient.map a = b) :
    ∃ a : B ⟶ K, i ≫ a = v ∧ quotient.map a = b := by
  obtain ⟨a, rfl, rfl⟩ := hu
  obtain ⟨G, hG, e⟩ := lift_cylinder i.right H j a.right hj
  have t := marked_extend (B := B) (K := K) G i h hG
  refine ⟨pointedEndpoint G t k, Under.UnderMorphism.ext ?_, ?_⟩
  · change i.right ≫ endpoint B.right k ≫ G = _
    rw [← endpoint_comp_assoc, hG, hk]
  · exact (endpoint_quotient_eq G t k j).trans
      (congrArg quotient.map (Under.UnderMorphism.ext e))

private theorem extends_iff {u v : A ⟶ K} (H : PointedSSet.Homotopy u v) :
    (∃ a : B ⟶ K, i ≫ a = u ∧ quotient.map a = b) ↔
      ∃ a : B ⟶ K, i ≫ a = v ∧ quotient.map a = b := by
  have h₀ : endpoint A.right 1 ≫ H.hom.h = u.right := by
    rw [endpoint_one]; exact H.hom.h₀
  have h₁ : endpoint A.right 0 ≫ H.hom.h = v.right := by
    rw [endpoint_zero]; exact H.hom.h₁
  exact ⟨extend_step i b H.hom.h H.marked 1 0 h₀ h₁,
    extend_step i b H.hom.h H.marked 0 1 h₁ h₀⟩

/-- A homotopy extension to a Kan target can be made into a strict extension
without changing its prescribed class on the ambient object. -/
theorem exists_strict_extension (f : A ⟶ K) (e : quotient.map i ≫ b = quotient.map f) :
    ∃ g : B ⟶ K, i ≫ g = f ∧ quotient.map g = b := by
  have aux {u v : A ⟶ K} (h : quotient.map u = quotient.map v) :
      (∃ a : B ⟶ K, i ≫ a = u ∧ quotient.map a = b) ↔
        ∃ a : B ⟶ K, i ≫ a = v ∧ quotient.map a = b := by
    rw [quotient_eq_iff] at h
    induction h with
    | rel x y r => exact extends_iff i b (Nonempty.some r)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  obtain ⟨g, hg⟩ := quotient.map_surjective b
  exact (aux (u := i ≫ g) (by rw [quotient.map_comp, hg, e])).mp ⟨g, rfl, hg⟩

end EtaleHomotopy.Whitehead
