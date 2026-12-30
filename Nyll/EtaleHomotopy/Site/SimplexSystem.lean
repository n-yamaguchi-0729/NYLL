/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ExactTower
public import Nyll.EtaleHomotopy.Site.SimplexChains
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Exactness of the system of augmented simplex chains

The augmented chains are exact as a diagram of abelian groups, before
passing to any étale site. Pulling this resolution back along a chosen
indexing functor permits resolving one simplicial direction at a time.
-/

@[expose] public section

open CategoryTheory

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits Opposite
open scoped Simplicial

namespace SimplexResolution

noncomputable section

variable (R : Ab.{u + 1})

/-- The system of simplex chains, viewed as a diagram on the double opposite. -/
abbrev chainSystem : (SimplexCategoryᵒᵖ)ᵒᵖ ⥤ ChainComplex Ab.{u + 1} ℕ :=
  (opOpEquivalence SimplexCategory).functor ⋙ SSet.stdSimplex.{0} ⋙
    (SSet.chainComplexFunctor.{0} Ab.{u + 1}).obj R

/-- Augmented simplex chains as systems on the simplex category. -/
def system : ℕ → (SimplexCategoryᵒᵖ)ᵒᵖ ⥤ Ab.{u + 1}
  | 0 => (Functor.const _).obj R
  | n + 1 => chainSystem R ⋙ HomologicalComplex.eval _ _ n

/-- Boundary of the augmented simplex chains, including the augmentation. -/
def boundary : ∀ i, system R (i + 1) ⟶ system R i
  | 0 =>
    { app := fun U ↦ augmentation R U.unop.unop
      naturality := by
        intro U V f
        let a := SSet.stdSimplex.{0}.map f.unop.unop
        change (SSet.chainComplexMap a R).f 0 ≫ augmentation R _ =
          augmentation R _ ≫ 𝟙 _
        rw [Category.comp_id]
        apply SSet.chainComplex_hom_ext
        intro x
        rw [SSet.ι_chainComplexMap_f_assoc, ι_augmentation, ι_augmentation] }
  | i + 1 =>
    Functor.whiskerLeft (chainSystem R) (HomologicalComplex.dNatTrans _ _ (i + 1) i)

theorem boundary_comp (i : ℕ) : boundary R (i + 1) ≫ boundary R i = 0 := by
  apply NatTrans.ext
  funext U
  cases i with
  | zero => exact d_augmentation R U.unop.unop
  | succ i => exact (chains R U.unop.unop).d_comp_d (i + 2) (i + 1) i

theorem boundary_exact (i : ℕ) : (ShortComplex.mk _ _ (boundary_comp R i)).Exact := by
  let S := ShortComplex.mk _ _ (boundary_comp R i)
  apply S.exact_iff_isZero_homology.mpr
  rw [Functor.isZero_iff]
  intro U
  let e := (evaluation (SimplexCategoryᵒᵖ)ᵒᵖ Ab.{u + 1}).obj U
  refine IsZero.of_iso ?_ (S.mapHomologyIso e).symm
  apply (S.map e).exact_iff_isZero_homology.mp
  cases i with
  | zero =>
    apply ShortComplex.exact_of_g_is_cokernel
    exact augmentationIsCokernel R U.unop.unop
  | succ i =>
    exact ((chains R U.unop.unop).exactAt_iff' (i + 2) (i + 1) i
      (ChainComplex.prev ℕ _) (ChainComplex.next_nat_succ i)).mp
        (exactAt_succ R U.unop.unop i)

/-- The exact augmented resolution on the simplex indexing category. -/
def systemTower : ExactTower ((SimplexCategoryᵒᵖ)ᵒᵖ ⥤ Ab.{u + 1}) where
  obj := system R
  d := boundary R
  zero := boundary_comp R
  exact := boundary_exact R
  epi := by
    rw [NatTrans.epi_iff_epi_app]
    exact fun U ↦ epi_of_isColimit_cofork (augmentationIsCokernel R U.unop.unop)

end

end SimplexResolution

end EtaleHomotopy
