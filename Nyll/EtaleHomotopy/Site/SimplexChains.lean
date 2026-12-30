/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Augmented chains of standard simplices

The presheaf resolution used in Friedlander, Proposition 2.4, will
evaluate on each étale open to this complex. We use the extra degeneracy
to prove its positive-degree exactness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

open Opposite
open scoped Simplicial

namespace SimplexResolution

noncomputable section

variable (R : Ab.{u + 1}) (m : SimplexCategory)

/-- The standard simplex is connected. -/
theorem connected : (SSet.stdSimplex.{0}.obj m).IsConnected := by
  let e := SSet.Augmented.StandardSimplex.extraDegeneracy.{0} m
  let X := SSet.stdSimplex.{0}.obj m
  have h (x : X _⦋0⦌) : SSet.π₀.mk (e.s' ((SSet.Augmented.stdSimplex.obj m).hom.app _ x)) =
      SSet.π₀.mk x := by
    have h₀ : X.δ 0 (e.s 0 x) = x := ConcreteCategory.congr_hom (e.s_comp_δ₀ 0) x
    have h₁ : X.δ 1 (e.s 0 x) = e.s' ((SSet.Augmented.stdSimplex.obj m).hom.app _ x) :=
      ConcreteCategory.congr_hom e.s₀_comp_δ₁ x
    have hh := SSet.π₀.sound (SSet.Edge.mk' (X := X) (e.s 0 x))
    rw [h₀, h₁] at hh
    exact hh
  refine (SSet.isConnected_iff X).mpr ⟨⟨?_⟩, ⟨SSet.stdSimplex.objMk (OrderHom.const _ 0)⟩⟩
  intro x y
  obtain ⟨a, rfl⟩ := x.mk_surjective
  obtain ⟨b, rfl⟩ := y.mk_surjective
  refine (h a).symm.trans (Eq.trans ?_ (h b))
  have : Subsingleton (SSet.Augmented.stdSimplex.{0}.obj m).right :=
    inferInstanceAs (Subsingleton (⊤_ (Type 0)))
  exact congrArg (fun t ↦ SSet.π₀.mk (e.s' t)) (Subsingleton.elim _ _)

/-- Chains of the standard simplex with coefficients in `R`. -/
abbrev chains : ChainComplex Ab.{u + 1} ℕ := (SSet.stdSimplex.{0}.obj m).chainComplex R

/-- The extra degeneracy kills all positive homology groups. -/
theorem exactAt_succ (i : ℕ) : (chains R m).ExactAt (i + 1) := by
  let e := SSet.Augmented.StandardSimplex.extraDegeneracy.{0} m
  let h := (e.map (sigmaConst.obj R)).homotopyEquiv
  exact (quasiIsoAt_iff_exactAt' h.hom (i + 1)
    (ChainComplex.exactAt_succ_single_obj _ _)).mp inferInstance

/-- The augmentation sends each vertex to the identity copy of `R`. -/
abbrev augmentation : (chains R m).X 0 ⟶ R :=
  SSet.π₀.fromChainComplexXZero (SSet.stdSimplex.{0}.obj m) R ≫ Sigma.desc (fun _ ↦ 𝟙 R)

@[reassoc]
theorem ι_augmentation (x : (SSet.stdSimplex.{0}.obj m) _⦋0⦌) :
    (SSet.stdSimplex.obj m).ιChainComplex x ≫ augmentation R m = 𝟙 R := by
  unfold augmentation
  rw [SSet.π₀.comp_fromChainComplexXZero_assoc, Sigma.ι_comp_desc]

theorem d_augmentation : (chains R m).d 1 0 ≫ augmentation R m = 0 := by
  unfold augmentation
  rw [SSet.π₀.d_fromChainComplexXZero_assoc, zero_comp]

/-- The augmentation is the cokernel of the first differential. -/
def augmentationIsCokernel :
    IsColimit (CokernelCofork.ofπ (augmentation R m) (d_augmentation R m)) := by
  let X := SSet.stdSimplex.{0}.obj m
  have : X.IsConnected := connected m
  have : IsIso (X.homology₀ε R) := inferInstance
  unfold SSet.homology₀ε at this
  rw [isIso_comp_left_iff] at this
  have : IsIso (Sigma.desc (fun _ : SSet.π₀ X ↦ 𝟙 R)) := this
  let e := asIso (Sigma.desc (fun _ : SSet.π₀ X ↦ 𝟙 R))
  refine IsColimit.ofIsoColimit (X.isColimitCokernelCoforkChainComplexDOneZero R) ?_
  exact Cofork.ext e rfl

end

end SimplexResolution

end EtaleHomotopy
