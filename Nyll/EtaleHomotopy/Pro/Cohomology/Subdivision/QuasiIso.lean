/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Criterion
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.SmallChains
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Limits.MonoCoprod

/-!
# The small chains theorem

For any open cover, the inclusion of the singular simplices lying in
individual members induces an isomorphism on integral homology.
-/

@[expose] public section

open CategoryTheory Limits Preadditive Opposite HomologicalComplex
open scoped Simplicial

universe u v s t

namespace EtaleHomotopy.Subdivision

/-- A simplicial injection gives a degreewise monomorphism of chains. -/
theorem mono_chains_f {A B : SSet.{u}} (f : A ⟶ B) [Mono f]
    {C : Type s} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C] (R : C) (n : ℕ) :
    Mono ((SSet.chainComplexMap f R).f n) :=
  inferInstanceAs (Mono ((sigmaConst.obj R).map (f.app (op ⦋n⦌))))

private theorem isIso_of_bijective_integral {M N : AddCommGrpCat.{u}} (f : M ⟶ N)
    (h : Function.Bijective (rightComp integral f)) : IsIso f := by
  rw [ConcreteCategory.isIso_iff_bijective]
  apply ((AddCommGrpCat.uliftZMultiplesAddEquiv M).toEquiv.bijective_comp _).mp
  exact (Equiv.comp_bijective (rightComp integral f)
    (AddCommGrpCat.uliftZMultiplesAddEquiv N).toEquiv).mpr h

/-- The inclusion of the small singular simplices for an open cover
is an integral homology equivalence. -/
theorem quasiIso_smallSimplices {X : TopCat.{u}} {I : Type t} (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    QuasiIso (SSet.chainComplexMap (smallSimplices U).ι integral.{u}) := by
  have : Projective integral.{u} :=
    (Projective.projective_iff_preservesEpimorphisms_coyoneda_obj _).mpr
      (Functor.PreservesEpimorphisms.of_iso AddCommGrpCat.coyonedaObjIsoForget.symm)
  have : ∀ n, Mono ((SSet.chainComplexMap (smallSimplices U).ι integral.{u}).f n) :=
    mono_chains_f _ _
  refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_⟩
  exact isIso_of_bijective_integral _ (bijective_of_iteration _ _ _ (sd_small U integral.{u})
    integral.{u} (fun _ ↦ chain_small_after U hU hcover) ((singular X).homotopy _)
    ((small U).homotopy _) n)

end EtaleHomotopy.Subdivision
