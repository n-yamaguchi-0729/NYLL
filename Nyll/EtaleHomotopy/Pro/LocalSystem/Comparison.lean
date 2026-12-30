/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Constant

/-!
# Naturality of the constant-coefficient comparison

For a fixed simplicial base the cochain comparison for the constant
local system is natural on the entire slice. This gives a comparison
of the cohomology diagrams needed for the filtered colimit.
-/

@[expose] public section

open CategoryTheory Opposite Limits AlgebraicTopology
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y Z : SSet.{u}} {A : Type s} [Category.{v} A]

variable [HasProducts.{u} A] [Preadditive A] (M : A)

/-- The product comparison commutes with pullback along simplicial maps. -/
theorem constantCochainsIso_naturality (f : X ⟶ Y) :
    (alternatingCofaceMapComplex A).map ((constant Y M).pull f) ≫
      (constantCochainsIso M X).hom =
    (constantCochainsIso M Y).hom ≫ (simplicialCochains M).map f.op := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  refine Fan.IsLimit.hom_ext (cochainFanIsLimit M X n) _ _ fun x ↦ ?_
  change ((constant Y M).pullSections f ⦋n⦌ ≫ (constantSectionsIso M X n).hom) ≫
    cochainEval M X x = ((constantSectionsIso M Y n).hom ≫
      ((simplicialCochains M).map f.op).f n) ≫ cochainEval M X x
  erw [Category.assoc ((constant Y M).pullSections f ⦋n⦌),
    Category.assoc (constantSectionsIso M Y n).hom,
    constantSectionsIso_hom_eval M X x, simplicialCochains_map_eval M f x]
  exact ((constant Y M).pullSections_eval f x).trans
    (constantSectionsIso_hom_eval M Y (f.app _ x)).symm

omit [Preadditive A] in
/-- A constant system yields ordinary pullback even on the slice. -/
theorem pullAlong_constant {q : X ⟶ Z} {r : Y ⟶ Z} (f : X ⟶ Y) (h : f ≫ r = q) :
    (constant Z M).pullAlong f h = (constant Y M).pull f := by
  subst q
  rfl

/-- The cochain comparison is natural for objects in a slice category. -/
noncomputable def overConstantCochainsIso (S : SSet.{u}) :
    (constant S M).over ⋙ alternatingCofaceMapComplex A ≅
      (Over.forget S).op ⋙ simplicialCochains M :=
  NatIso.ofComponents (fun U ↦ constantCochainsIso M U.unop.left)
    fun {_ _} f ↦ by
      change (alternatingCofaceMapComplex A).map
        ((constant S M).pullAlong f.unop.left (Over.w f.unop)) ≫ _ = _
      rw [pullAlong_constant]
      exact constantCochainsIso_naturality M f.unop.left

/-- On constant systems, cohomology on the slice is ordinary simplicial
cohomology of the domains. -/
noncomputable def overConstantCohomologyIso [CategoryWithHomology A] (n : ℕ)
    (S : SSet.{u}) :
    (overCohomology S A n).obj (constant S M) ≅
      (Over.forget S).op ⋙ simplicialCohomology M n :=
  Functor.isoWhiskerRight (overConstantCochainsIso M S)
    (HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) n)

end EtaleHomotopy.LocalSystem
