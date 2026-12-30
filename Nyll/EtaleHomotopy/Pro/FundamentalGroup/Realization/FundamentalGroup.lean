/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Based
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Transport

/-!
# The unit of singular realization induces an isomorphism on π₁

Transport comparison and injectivity on components make restriction
bijective on all representations of the based group. Applying this to
the identity representations yields the inverse on loops. Consequently
the original simplicial π₁ descends to the pointed homotopy category.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- A comparison on transport with every group, injective on components,
induces a bijection on the based fundamental groups. -/
theorem bijective_mapFundamentalGroup_of_comparison {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : Function.Injective (SSet.mapπ₀ f))
    (h : ∀ (G : Type u) [Group G], EdgeCocycle.Comparison G f)
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (e : f.app _ x = y) :
    Function.Bijective (mapFundamentalGroup f e) := by
  let φ := mapFundamentalGroup f e
  obtain ⟨ψ, hψ⟩ := ((h (fundamentalGroup x)).bijective_precomp hf e).surjective (MonoidHom.id _)
  have hl : Function.LeftInverse ψ φ := fun γ ↦ DFunLike.congr_fun hψ γ
  have hr : φ.comp ψ = MonoidHom.id _ := by
    apply ((h (fundamentalGroup y)).bijective_precomp hf e).injective
    exact MonoidHom.ext fun γ ↦ congrArg φ (hl γ)
  exact ⟨hl.injective, Function.RightInverse.surjective
    (show Function.RightInverse ψ φ from fun γ ↦ DFunLike.congr_fun hr γ)⟩

/-- The realization unit is an isomorphism on fundamental groups at any vertex. -/
theorem bijective_mapFundamentalGroup_realizationUnit (X : SSet.{u}) {x : X _⦋0⦌}
    {y : TopCat.toSSet.obj |X| _⦋0⦌} (h : (sSetTopAdj.unit.app X).app _ x = y) :
    Function.Bijective (mapFundamentalGroup (sSetTopAdj.unit.app X) h) :=
  bijective_mapFundamentalGroup_of_comparison _
    ((CategoryTheory.isIso_iff_bijective
      (SSet.π₀Functor.map (sSetTopAdj.unit.app X))).mp inferInstance).injective
    (fun G _ ↦ transportComparison G X) h

instance isIso_toSingularRealizationπ₁_app (X : PointedSSet.{u}) :
    IsIso (toSingularRealizationπ₁.app X) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact bijective_mapFundamentalGroup_realizationUnit X.right
    (map_baseVertex ((PointedSSet.toWithUnit sSetTopAdj.unit).app X))

instance isIso_toSingularRealizationπ₁ : IsIso toSingularRealizationπ₁.{u} :=
  NatIso.isIso_of_isIso_app _

/-- The natural identification of simplicial π₁ with π₁ after singular realization. -/
def singularRealizationπ₁Iso : simplicialπ₁.{u} ≅ singularRealizationπ₁ :=
  asIso toSingularRealizationπ₁

/-- Simplicial fundamental groups invert the pointed weak equivalences. -/
theorem simplicialπ₁_inverts :
    pointedWeakEquivalences.{u}.IsInvertedBy simplicialπ₁ :=
  fun _ _ f hf ↦ (NatIso.isIso_map_iff singularRealizationπ₁Iso f).mpr
    (singularRealizationπ₁_inverts f hf)

/-- The based fundamental group on the pointed homotopy category. -/
def homotopyπ₁ : HoPointedSSet.{u} ⥤ GrpCat.{u} :=
  Localization.lift _ simplicialπ₁_inverts pointedHomotopyType

/-- The localized fundamental group agrees with the original simplicial group. -/
def homotopyπ₁Iso : pointedHomotopyType.{u} ⋙ homotopyπ₁ ≅ simplicialπ₁ :=
  Localization.fac _ simplicialπ₁_inverts _

end EtaleHomotopy
