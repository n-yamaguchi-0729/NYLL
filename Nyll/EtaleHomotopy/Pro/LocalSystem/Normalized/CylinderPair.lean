/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Equality

/-!
# A cylinder on a simplicial pair

For a map `i : A ⟶ X`, take the side over the image of `A` together
with the initial end, and then add the final end. The first subcomplex
deformation retracts onto the initial end.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.RelativeCylinder

variable {A X : SSet.{u}} (i : A ⟶ X)

/-- The side over `A` and the initial end of the cylinder. -/
def near : (X ⊗ Δ[1]).Subcomplex :=
  SSet.Subcomplex.range (i ▷ Δ[1]) ⊔ SSet.Subcomplex.range SSet.ι₀

/-- The side over `A` and both ends of the cylinder. -/
def side : (X ⊗ Δ[1]).Subcomplex :=
  near i ⊔ SSet.Subcomplex.range SSet.ι₁

/-- The initial end of the smaller cylinder subcomplex. -/
def nearBase : X ⟶ (near i).toSSet :=
  SSet.Subcomplex.lift SSet.ι₀ le_sup_right

/-- Projection from the smaller cylinder subcomplex to the base. -/
def nearProjection : (near i).toSSet ⟶ X := (near i).ι ≫ fst X Δ[1]

/-- Restrict the minimum homotopy to the union of the side and the initial end. -/
def nearMinimum : (near i).toSSet ⊗ Δ[1] ⟶ (near i).toSSet :=
  SSet.Subcomplex.lift ((near i).ι ▷ Δ[1] ≫ cylinderMinimum X) (by
    rintro m _ ⟨⟨⟨x, hx⟩, t⟩, rfl⟩
    rcases hx with ⟨a, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨(cylinderMinimum A).app _ (a, t), rfl⟩
    · refine Or.inr ⟨y, ?_⟩
      refine Prod.ext rfl (SSet.stdSimplex.ext (n := 1) (d := m.unop.len) _ _ fun k ↦ ?_)
      exact (min_eq_left (Fin.zero_le _)).symm)

/-- Contraction of the side together with the initial end, fixing the base. -/
def nearContraction :
    SSet.Homotopy (nearProjection i ≫ nearBase i) (𝟙 (near i).toSSet) where
  h := nearMinimum i
  h₀ := by
    apply (cancel_mono (near i).ι).mp
    exact congrArg ((near i).ι ≫ ·) (cylinderContraction X).h₀
  h₁ := by
    apply (cancel_mono (near i).ι).mp
    exact congrArg ((near i).ι ≫ ·) (cylinderContraction X).h₁
  rel := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact False.elim x.1.property

theorem nearProjection_weakEquivalence : simplicialWeakEquivalences (nearProjection i) :=
  simplicialWeakEquivalence_of_deformation (i := nearBase i) rfl (nearContraction i)

end EtaleHomotopy.RelativeCylinder
