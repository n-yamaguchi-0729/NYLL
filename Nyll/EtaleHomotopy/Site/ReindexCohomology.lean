/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.Cohomology
public import Nyll.EtaleHomotopy.Site.ReindexSections
public import Nyll.EtaleHomotopy.Site.TransportDelta

/-!
# The map on cohomology induced by restriction of a diagram

Reindexing is exact on abelian sheaves. Its comparison on constant
integer sheaves induces a map on Ext compatible with the long exact
sequences. For a final indexing functor its degree zero is invertible.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

namespace ExactTower.Comparison

-- Work with the cohomology functors themselves before specializing to étale sites.
variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J Ab.{u + 1}] [HasSheafify K Ab.{u + 1}]
  [HasExt.{u + 1} (Sheaf J Ab.{u + 1})] [HasExt.{u + 1} (Sheaf K Ab.{u + 1})]
  (L : Sheaf J Ab.{u + 1} ⥤ Sheaf K Ab.{u + 1}) [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (φ : (constantSheaf K Ab.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶
    L.obj ((constantSheaf J Ab.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))))

/-- The map on sheaf cohomology associated to an exact functor and
a comparison of the constant sheaves of integers. -/
def transportCohomology (n : ℕ) :
    Sheaf.functorH.{u + 1} J n ⟶ L ⋙ Sheaf.functorH K n where
  app F := AddCommGrpCat.ofHom (transport φ F n)
  naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _
    (transport_naturality φ g n)

private theorem transportCohomology_δ {S : ShortComplex (Sheaf J Ab.{u + 1})}
    (hS : S.ShortExact) (n : ℕ) :
    (transportCohomology L φ n).app S.X₃ ≫
        AddCommGrpCat.ofHom (Sheaf.H.δ (hS.map_of_exact L) n (n + 1) rfl) =
      AddCommGrpCat.ofHom (Sheaf.H.δ hS n (n + 1) rfl) ≫
        (transportCohomology L φ (n + 1)).app S.X₁ :=
  ConcreteCategory.hom_ext _ _ (transport_δ φ hS n)

private theorem isIso_transportCohomology_zero
    (h : ∀ F : Sheaf J Ab.{u + 1}, Function.Bijective (fun g : _ ⟶ F ↦ φ ≫ L.map g)) :
    IsIso (transportCohomology L φ 0) := by
  have hF : ∀ F, IsIso ((transportCohomology L φ 0).app F) := fun F ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_transport_zero.{u + 1} φ F (h F))
  exact NatIso.isIso_of_isIso_app _

end ExactTower.Comparison

open ExactTower.Comparison

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  (X : J ⥤ Scheme.{u}) (a : K ⥤ J)

/-- Cohomology after restriction as a δ-functor on the source. -/
abbrev reindexDelta : DeltaFunctor (AbelianSheaf X) Ab.{u + 1} :=
  ModuleSheafCohomology.extDeltaFunctor (reindexSheaf X a Ab.{u + 1})
    ((constantSheaf (etaleTopology (a ⋙ X)) _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))

section

/-- The étale site of a diagram has Ext groups in the universe of its coefficients.
Specializing the Grothendieck abelian instance here keeps the terms for transport small. -/
local instance (priority := high) abelianSheafHasExt :
    HasExt.{u + 1} (AbelianSheaf X) :=
  IsGrothendieckAbelian.hasExt _

/-- Restriction on étale cohomology, natural in the sheaf. -/
def reindexCohomology (n : ℕ) :
    cohomology X n ⟶ reindexSheaf X a Ab.{u + 1} ⋙ cohomology (a ⋙ X) n :=
  transportCohomology (reindexSheaf X a Ab.{u + 1})
    (reindexConstant X a Ab.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom n

theorem isIso_reindexCohomology_zero [a.Final] : IsIso (reindexCohomology X a 0) := by
  let R := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  refine isIso_transportCohomology_zero (reindexSheaf X a Ab.{u + 1})
    (reindexConstant X a Ab.{u + 1} R).hom fun F ↦ ?_
  convert (reindexSections X a R F).bijective using 1
  exact funext fun g ↦ (reindexSections_apply X a R F g).symm

end

/-- Restricting the indexing diagram commutes with connecting homomorphisms. -/
@[reassoc]
theorem reindexCohomology_δ {S : ShortComplex (AbelianSheaf X)}
    (hS : S.ShortExact) (n : ℕ) :
    (reindexCohomology X a n).app S.X₃ ≫
        AddCommGrpCat.ofHom (Sheaf.H.δ (hS.map_of_exact (reindexSheaf X a _)) n (n + 1) rfl) =
      AddCommGrpCat.ofHom (Sheaf.H.δ hS n (n + 1) rfl) ≫
        (reindexCohomology X a (n + 1)).app S.X₁ :=
  transportCohomology_δ (reindexSheaf X a Ab.{u + 1})
    (reindexConstant X a Ab.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom hS n

end EtaleHomotopy
