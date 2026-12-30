/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Simplicial.Components
public import Nyll.EtaleHomotopy.Pro.Homotopy.Category

/-!
# Connected components of homotopy types

Maps into a constant simplicial set correspond to continuous maps from
the realization into a discrete space. A homotopy equivalence gives a
bijection on the latter maps, so connected components descend to the
homotopy category.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y : SSet.{u}}

/-- The universal property of the components of a simplicial set tested
on continuous maps from its realization to a discrete space. -/
noncomputable def π₀DiscreteEquiv (X : SSet.{u}) (T : Type u) :
    (X.π₀ ⟶ T) ≃ (SSet.toTop.obj X ⟶ TopCat.discrete.obj T) :=
  (π₀ConstAdjunction.homEquiv X T).trans
    ((TopCat.toSSetIsoConst (TopCat.discrete.obj T)).symm.homToEquiv.trans
      (sSetTopAdj.homEquiv X _).symm)

/-- Naturality of the comparison for discrete targets. -/
theorem π₀DiscreteEquiv_naturality {T : Type u} (f : X ⟶ Y) (g : Y.π₀ ⟶ T) :
    π₀DiscreteEquiv X T (SSet.π₀Functor.map f ≫ g) =
      SSet.toTop.map f ≫ π₀DiscreteEquiv Y T g := by
  let e := (TopCat.toSSetIsoConst (TopCat.discrete.obj T)).symm
  change (sSetTopAdj.homEquiv X _).symm
    (π₀ConstAdjunction.homEquiv X T (SSet.π₀Functor.map f ≫ g) ≫ e.hom) =
    _ ≫ (sSetTopAdj.homEquiv Y _).symm (π₀ConstAdjunction.homEquiv Y T g ≫ e.hom)
  erw [π₀ConstAdjunction.homEquiv_naturality_left, Category.assoc,
    sSetTopAdj.homEquiv_naturality_left_symm]

private theorem eq_of_homotopic {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TotallyDisconnectedSpace B] {f g : C(A, B)} (h : f.Homotopic g) : f = g := by
  obtain ⟨H⟩ := h
  refine ContinuousMap.ext fun x ↦ ?_
  have e := TotallyDisconnectedSpace.eq_of_continuous (fun t ↦ H (t, x))
    (H.continuous.comp (continuous_id.prodMk continuous_const)) 0 1
  exact (H.apply_zero x).symm.trans (e.trans (H.apply_one x))

private theorem bijective_precomp {A B D : TopCat.{u}} [TotallyDisconnectedSpace D]
    (f : A ⟶ B) (e : ContinuousMap.HomotopyEquiv A B) (he : e.toFun = f.hom) :
    Function.Bijective (fun g : B ⟶ D ↦ f ≫ g) := by
  let v : B ⟶ A := TopCat.ofHom e.invFun
  have hl : Function.LeftInverse (fun g : A ⟶ D ↦ v ≫ g) (fun g : B ⟶ D ↦ f ≫ g) := by
    intro g
    apply TopCat.hom_ext
    rw [TopCat.hom_comp, TopCat.hom_comp, ← he]
    exact eq_of_homotopic ((ContinuousMap.Homotopic.refl g.hom).comp e.right_inv)
  have hr : Function.RightInverse (fun g : A ⟶ D ↦ v ≫ g) (fun g : B ⟶ D ↦ f ≫ g) := by
    intro g
    apply TopCat.hom_ext
    rw [TopCat.hom_comp, TopCat.hom_comp, ← he]
    exact eq_of_homotopic ((ContinuousMap.Homotopic.refl g.hom).comp e.left_inv)
  exact ⟨hl.injective, hr.surjective⟩

/-- A simplicial weak equivalence induces an isomorphism on connected components. -/
theorem simplicialWeakEquivalences_π₀ :
    simplicialWeakEquivalences.{u}.IsInvertedBy SSet.π₀Functor := by
  intro X Y f h
  obtain ⟨e, he⟩ := h
  refine isIso_of_coyoneda_map_bijective _ fun T ↦ ?_
  apply ((π₀DiscreteEquiv X T).bijective.of_comp_iff' _).mp
  have hcomp : (π₀DiscreteEquiv X T) ∘ (fun g : Y.π₀ ⟶ T ↦ SSet.π₀Functor.map f ≫ g) =
      (fun g ↦ SSet.toTop.map f ≫ g) ∘ π₀DiscreteEquiv Y T :=
    funext (π₀DiscreteEquiv_naturality f)
  erw [hcomp]
  exact (bijective_precomp _ e he).comp (π₀DiscreteEquiv Y T).bijective

/-- Connected components on the homotopy category of simplicial sets. -/
noncomputable def homotopyπ₀ : HoSSet.{u} ⥤ Type u :=
  Localization.lift _ simplicialWeakEquivalences_π₀ simplicialHomotopyType

/-- The functor on homotopy types recovers ordinary simplicial components. -/
noncomputable def homotopyπ₀Iso :
    simplicialHomotopyType.{u} ⋙ homotopyπ₀ ≅ SSet.π₀Functor :=
  Localization.fac _ simplicialWeakEquivalences_π₀ simplicialHomotopyType

end EtaleHomotopy
