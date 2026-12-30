/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Fiber
public import Nyll.EtaleFundamentalGroups.GaloisCategories.AutFunctorComparison
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso

/-!
# Changing the test object of a geometric point

The cartesian transition of each cover yields an isomorphism of fiber
functors. The associated change of basepoint intertwines the two point
homomorphisms with the actual NYLL map on scheme fundamental groups.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.PreGaloisCategory

universe u v w

variable {D : Type w} [Category.{v} D] (r : D ⥤ Scheme.{u}) {d e : D} (f : d ⟶ e)

/-- The chosen transition square identifies a cover with the canonical pullback. -/
def evaluationIso :
    evaluation r d ≅ evaluation r e ⋙ FiniteEtale.pullback (r.map f) :=
  NatIso.ofComponents (fun X =>
    MorphismProperty.Over.isoMk (X.cartesian f).isoPullback
      (X.cartesian f).isoPullback_hom_snd) (by
    intro X Y k
    apply (FiniteEtale.forget (r.obj d)).map_injective
    apply Over.OverMorphism.ext
    let g : pullback (X.proj.app e) (r.map f) ⟶ pullback (Y.proj.app e) (r.map f) :=
      ((FiniteEtale.pullback (r.map f)).map ((evaluation r e).map k)).hom.left
    have h₁ : g ≫ pullback.fst (Y.proj.app e) (r.map f) =
        pullback.fst (X.proj.app e) (r.map f) ≫ k.map.app e :=
      finiteEtaleBaseChange_map_left_fst (r.map f)
        ((FiniteEtale.equivStacks _).functor.map ((evaluation r e).map k))
    have h₂ : g ≫ pullback.snd (Y.proj.app e) (r.map f) =
        pullback.snd (X.proj.app e) (r.map f) :=
      MorphismProperty.Over.w ((FiniteEtale.pullback (r.map f)).map ((evaluation r e).map k))
    change k.map.app d ≫ (Y.cartesian f).isoPullback.hom = (X.cartesian f).isoPullback.hom ≫ g
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, h₁, ← Category.assoc _ _ (k.map.app e),
        IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst, k.map.naturality]
    · rw [Category.assoc, Category.assoc, h₂,
        IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_snd, k.over])

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ r.obj d)

/-- Change the test while keeping the geometric point over it. -/
def transition : fiber r d ξ ≅ fiber r e (ξ ≫ r.map f) :=
  Functor.isoWhiskerRight (evaluationIso r f) (FiniteEtale.fiber ξ) ≪≫
    Functor.associator (evaluation r e) (FiniteEtale.pullback (r.map f)) (FiniteEtale.fiber ξ) ≪≫
    Functor.isoWhiskerLeft (evaluation r e) (FiniteEtale.pullbackFiberIso (r.map f) ξ) ≪≫
    Iso.refl _

/-- On the geometric point groups the transition is compatible with the scheme morphism. -/
theorem transition_pointHom (σ : Aut (FiniteEtale.fiber ξ)) :
    continuousConjAut (transition r f ξ) (pointHom r d ξ σ) =
      pointHom r e (ξ ≫ r.map f) (FiniteEtale.fundamentalGroupHom (r.map f) ξ σ) := by
  have h : continuousConjAut (transition r f ξ) (pointHom r d ξ σ) =
      autHomOfCompIso (evaluation r d) (transition r f ξ) σ := by
    apply Aut.ext
    ext X x
    rfl
  rw [h]
  exact (autHomOfCompIso_isoFunctor (evaluationIso r f) _ σ).trans
    (autHomOfCompIso_comp (evaluation r e) (FiniteEtale.pullback (r.map f))
      (FiniteEtale.pullbackFiberIso _ _) (Iso.refl _) σ)

end Nyll.ModuliOfCurves.Cover
