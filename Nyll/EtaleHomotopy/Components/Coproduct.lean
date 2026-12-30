/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Components.Decomposition
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Connectedness of the component simplicial schemes

Taking connected components of schemes preserves coproducts. The
corresponding statement for simplicial schemes follows degreewise
and then by the adjunction for simplicial sets. Hence the components
of a summand inject into those of the whole, and the open and closed
pieces of the canonical decomposition are indecomposable.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy

private theorem sigmaComponent_injective {J : Type u} (A : J → Scheme.{u}) {i j : J}
    (x : A i) (y : A j)
    (h : ConnectedComponents.mk (Sigma.ι A i x) = ConnectedComponents.mk (Sigma.ι A j y)) :
    (⟨i, ConnectedComponents.mk x⟩ : Σ k, ConnectedComponents (A k)) =
      ⟨j, ConnectedComponents.mk y⟩ := by
  let s := connectedComponent (Sigma.ι A j y)
  have hc : IsConnected ((sigmaMk A).symm '' s) :=
    isConnected_connectedComponent.image _ (sigmaMk A).symm.continuous.continuousOn
  obtain ⟨k, t, ht, e⟩ := Sigma.isConnected_iff.mp hc
  have mem {l : J} (z : A l) (hz : Sigma.ι A l z ∈ s) :
      (Sigma.mk l z : Σ k, A k) ∈ Sigma.mk k '' t := by
    rw [← e]
    exact ⟨_, hz, by rw [← sigmaMk_mk, Homeomorph.symm_apply_apply]⟩
  obtain ⟨x', hx, ex⟩ := mem x (ConnectedComponents.coe_eq_coe'.mp h)
  obtain ⟨y', hy, ey⟩ := mem y mem_connectedComponent
  let label (z : Σ k, A k) : Σ k, ConnectedComponents (A k) :=
    ⟨z.1, ConnectedComponents.mk z.2⟩
  have he : ConnectedComponents.mk x' = ConnectedComponents.mk y' :=
    ConnectedComponents.coe_eq_coe'.mpr (ht.isPreconnected.subset_connectedComponent hy hx)
  exact (congrArg label ex).symm.trans ((congrArg (Sigma.mk k) he).trans (congrArg label ey))

private theorem preservesColimit_schemeComponents {J : Type u} (A : J → Scheme.{u}) :
    PreservesColimit (Discrete.functor A) schemeComponents := by
  refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct A) ?_
  refine (isColimitMapCoconeCofanMkEquiv schemeComponents A (Sigma.ι A)).symm ?_
  apply Nonempty.some
  rw [Cofan.nonempty_isColimit_iff_bijective_fromSigma]
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe (α := A i) a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe (α := A j) b
    exact sigmaComponent_injective A x y h
  · intro c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe (α := (∐ A : Scheme.{u})) c
    obtain ⟨⟨i, x⟩, rfl⟩ := (sigmaMk A).surjective z
    rw [sigmaMk_mk]
    exact ⟨⟨i, ConnectedComponents.mk x⟩, rfl⟩

/-- Arbitrary small disjoint unions commute with connected components of schemes. -/
theorem schemeComponents_preservesCoproducts (J : Type v) [Small.{u} J] :
    PreservesColimitsOfShape (Discrete J) schemeComponents.{u} := by
  let := fun A : Shrink.{u} J → Scheme.{u} => preservesColimit_schemeComponents A
  let : PreservesColimitsOfShape (Discrete (Shrink.{u} J)) schemeComponents.{u} :=
    preservesColimitsOfShape_of_discrete _
  exact preservesColimitsOfShape_of_equiv (Discrete.equivalence (equivShrink J).symm) _

variable {J : Type v} [Small.{u} J] {A : J → SimplicialObject Scheme.{u}}

/-- A coproduct of simplicial schemes induces a disjoint union of their
sets of connected components. -/
def isColimitπ₀Cofan {Y : SimplicialObject Scheme.{u}} (f : ∀ j, A j ⟶ Y)
    (h : IsColimit (Cofan.mk Y f)) :
    IsColimit (Cofan.mk (components.obj Y).π₀ fun j =>
      SSet.π₀Functor.map (components.map (f j))) := by
  letI : PreservesColimitsOfSize.{v, v} SSet.π₀Functor.{u} :=
    π₀ConstAdjunction.leftAdjoint_preservesColimits
  refine isColimitCofanMkObjOfIsColimit SSet.π₀Functor _ _ ?_
  refine evaluationJointlyReflectsColimits _ fun s => ?_
  refine (isColimitMapCoconeCofanMkEquiv _ _ _).symm ?_
  letI := schemeComponents_preservesCoproducts.{u} J
  exact isColimitCofanMkObjOfIsColimit schemeComponents _ _
    (isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj s) _ _ h)

variable (X : SimplicialObject Scheme.{u}) [IsLocallyNoetherian (X _⦋0⦌)]
  (c : (components.obj X).π₀)

/-- Each simplicial scheme in the decomposition is connected. -/
theorem componentScheme_connected : (components.obj (componentScheme X c)).IsConnected := by
  refine (SSet.isConnected_iff _).mpr ⟨⟨fun x y => ?_⟩, ?_⟩
  · apply Cofan.inj_injective_of_isColimit
      (isColimitπ₀Cofan (componentInclusion X) (componentColimit X)) c
    exact (mapπ₀_componentInclusion X c x).trans (mapπ₀_componentInclusion X c y).symm
  · obtain ⟨x⟩ := componentScheme_nonempty X c
    exact ⟨ConnectedComponents.mk x⟩

/-- Friedlander, Proposition 5.2. In any decomposition of a single
component, exactly one summand has a point, and every other summand
is empty in all degrees. -/
theorem componentScheme_indecomposable (f : ∀ j, A j ⟶ componentScheme X c)
    (h : IsColimit (Cofan.mk _ f)) :
    ∃ j, Nonempty (A j _⦋0⦌) ∧ ∀ k, k ≠ j → ∀ s, IsEmpty ((A k).obj s) := by
  have hc := isColimitπ₀Cofan f h
  have hconn := componentScheme_connected X c
  obtain ⟨x⟩ := componentScheme_nonempty X c
  obtain ⟨j, d, _⟩ := Cofan.inj_jointly_surjective_of_isColimit hc
    (componentOfVertex (componentScheme X c) x)
  obtain ⟨y, rfl⟩ := componentOfVertex_surjective (A j) d
  refine ⟨j, ⟨y⟩, fun k hkj s => ⟨fun z => hkj ?_⟩⟩
  let v := (A k).map (SimplexCategory.const ⦋0⦌ s.unop 0).op z
  exact Cofan.eq_of_inj_apply_eq_of_isColimit hc (i₁ := k) (i₂ := j)
    (componentOfVertex (A k) v) (componentOfVertex (A j) y)
    (hconn.toSubsingleton.elim _ _)

end EtaleHomotopy
