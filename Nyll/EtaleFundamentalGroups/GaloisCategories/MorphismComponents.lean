/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Mathlib.CategoryTheory.Galois.Basic
import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberFunctorExactness
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategories.FiberFunctor
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import Mathlib.CategoryTheory.Limits.MonoCoprod
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Morphisms between given connected-component decompositions

Stacks Project Tag 0BN0 provides componentwise maps for the specified
decompositions. A singleton decomposition gives the factorization of a map
out of a connected object. The coproduct universal property identifies the
resulting map with the original one.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u v w z

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u} [Category.{v} C] [GaloisCategory C]

private theorem component_maps
    {ι : Type z} {κ : Type w} [Finite κ]
    (X : ι → C) (Y : κ → C) {A B : C}
    (iX : (i : ι) → X i ⟶ A) (hX : IsColimit (Cofan.mk A iX))
    (iY : (k : κ) → Y k ⟶ B) (hY : IsColimit (Cofan.mk B iY))
    [∀ i : ι, IsConnected (X i)] (f : A ⟶ B) :
    ∃ (α : ι → κ) (g : (i : ι) → X i ⟶ Y (α i)),
      ∀ i, g i ≫ iY (α i) = iX i ≫ f := by
  let F := CategoryTheory.GaloisCategory.getFiberFunctor C
  have : CategoryTheory.IsGaloisCategory (F ⋙ FintypeCat.incl) :=
    FiberFunctor.isGaloisCategory_incl F
  exact CategoryTheory.exists_component_maps (F ⋙ FintypeCat.incl)
    X Y A B iX iY hX hY (fun _ => inferInstance) f

/-- A map from a connected object factors through one summand of any given finite coproduct. -/
theorem exists_factor_through_given_coproduct_injection
    {κ : Type w} [Finite κ] (Y : κ → C) {B X : C}
    (j : (k : κ) → Y k ⟶ B) (hY : IsColimit (Cofan.mk B j))
    [IsConnected X] (f : X ⟶ B) :
    ∃ (k : κ) (g : X ⟶ Y k), g ≫ j k = f := by
  have colimit : IsColimit (Cofan.mk X (fun _ : Unit => 𝟙 X)) :=
    Cofan.IsColimit.mk _ (fun s => s.inj ())
  obtain ⟨α, g, comm⟩ := component_maps (fun _ : Unit => X) Y
    (fun _ => 𝟙 X) colimit j hY f
  exact ⟨α (), g (), (comm ()).trans (Category.id_comp f)⟩

/-- Every morphism between given coproduct decompositions is the coproduct of its
constructed component morphisms along a map between the given index types.
In particular this applies to arbitrary finite connected-component decompositions. -/
theorem exists_component_maps_of_given_coproduct_decompositions
    {ι : Type z} {κ : Type w} [Finite κ]
    (X : ι → C) (Y : κ → C) {A B : C}
    (iX : (i : ι) → X i ⟶ A) (hX : IsColimit (Cofan.mk A iX))
    (iY : (k : κ) → Y k ⟶ B) (hY : IsColimit (Cofan.mk B iY))
    [∀ i : ι, IsConnected (X i)] (f : A ⟶ B) :
    ∃ (α : ι → κ) (g : (i : ι) → X i ⟶ Y (α i)),
      f = Cofan.IsColimit.desc hX (fun i => g i ≫ iY (α i)) := by
  obtain ⟨α, g, hg⟩ := component_maps X Y iX hX iY hY f
  refine ⟨α, g, ?_⟩
  apply Cofan.IsColimit.hom_ext hX
  intro i
  exact (hg i).symm.trans
    (Cofan.IsColimit.fac hX (fun k => g k ≫ iY (α k)) i).symm

end CategoryTheory.PreGaloisCategory
