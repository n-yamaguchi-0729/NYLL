/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Affine
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.QuasiIso

/-!
# Small chains on a simplicial covering

Smallness is measured by projection to the space downstairs. Affine
restriction upstairs makes the subdivision homotopy available on both
the covering and its small subcomplex. The same mesh bound as downstairs
guarantees that each lifted singular simplex becomes small.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Preadditive Opposite HomologicalComplex Convexity
open scoped Simplicial

universe u t

namespace EtaleHomotopy.CartesianCover

open Subdivision

variable {A : SSet.{u}} {X : TopCat.{u}} {p : A ⟶ TopCat.toSSet.obj X}
  (hp : CartesianCover p) {I : Type t} (U : I → Set X)

/-- The affine structure on the inverse image of the small simplices. -/
def smallAffine : AffineRestriction ((smallSimplices U).preimage p).toSSet where
  act x f := ⟨hp.act x.val f, by
    change p.app _ (hp.act x.val f) ∈ (smallSimplices U).obj _
    rw [act_over]
    exact restrict_mem_smallSimplices U x.property f⟩
  act_id x := Subtype.ext (hp.diskLift_universal x.val)
  act_comp x f g := Subtype.ext (hp.act_comp x.val f g)
  act_face x i := Subtype.ext (hp.act_face x.val i)

/-- The subdivision maps on lifted small chains and all chains commute. -/
theorem sd_small :
    (hp.smallAffine U).sd integral.{u} ≫
      SSet.chainComplexMap ((smallSimplices U).preimage p).ι integral.{u} =
    SSet.chainComplexMap ((smallSimplices U).preimage p).ι integral.{u} ≫
      hp.affine.sd integral.{u} :=
  (hp.smallAffine U).sd_naturality _ hp.affine _ (fun _ _ ↦ rfl)

variable {n : ℕ}

private theorem restrict_small_after (x : A _⦋n⦌) (k : ℕ)
    {r : ℝ} (g : Affine n n) (hg : VertexBound g r)
    (h : ∀ f : Affine n n, VertexBound f (ratio n ^ k * r) →
      restrict (p.app _ x) f ∈ (smallSimplices U).obj _) :
    ∃ y : integral.{u} ⟶ (((smallSimplices U).preimage p).toSSet.chainComplex integral.{u}).X n,
      y ≫ (SSet.chainComplexMap ((smallSimplices U).preimage p).ι integral.{u}).f n =
        A.ιChainComplex (hp.act x g) ≫ (power (hp.affine.sd integral.{u}) k).f n := by
  induction k generalizing r g with
  | zero =>
    rw [pow_zero, one_mul] at h
    have e : hp.act x g ∈ ((smallSimplices U).preimage p).obj _ := by
      change p.app _ (hp.act x g) ∈ (smallSimplices U).obj _
      rw [act_over]
      exact h g hg
    refine ⟨((smallSimplices U).preimage p).toSSet.ιChainComplex ⟨_, e⟩, ?_⟩
    rw [SSet.ι_chainComplexMap_f, power_zero, HomologicalComplex.id_f, Category.comp_id]
    rfl
  | succ k ih =>
    rw [power_succ, HomologicalComplex.comp_f, AffineRestriction.ι_sd_assoc]
    let i := SSet.chainComplexMap ((smallSimplices U).preimage p).ι integral.{u}
    let H := (rightComp integral.{u} (i.f n)).range
    refine sdModel_mem integral.{u} n _ H fun f hf ↦ ?_
    rw [AffineRestriction.ι_evaluate_assoc,
      show hp.affine.act (hp.act x g) f = hp.act x (g.comp f) from (hp.act_comp _ _ _).symm]
    rw [pow_succ, mul_assoc] at h
    exact ih (g.comp f) (hf.vertexBound hg) h

variable (hU : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)

include hp hU hc

/-- A lifted simplex becomes small after sufficiently many subdivisions. -/
theorem simplex_small_after (x : A _⦋n⦌) :
    ∃ k : ℕ, ∃ y : integral.{u} ⟶
      (((smallSimplices U).preimage p).toSSet.chainComplex integral.{u}).X n,
      y ≫ (SSet.chainComplexMap ((smallSimplices U).preimage p).ι integral.{u}).f n =
        A.ιChainComplex x ≫ (power (hp.affine.sd integral.{u}) k).f n := by
  obtain ⟨l, hl⟩ := exists_subdivision_depth U hU hc (p.app _ x)
  have h := hp.restrict_small_after U x l _ (vertexBound_id n) (by rw [mul_one]; exact hl)
  rw [show hp.act x (ConvexSpace.AffineMap.id _) = x from hp.diskLift_universal x] at h
  exact ⟨l, h⟩

/-- Small lifted chains compute integral homology of the covering. -/
theorem quasiIso_small :
    QuasiIso (SSet.chainComplexMap ((smallSimplices U).preimage p).ι integral.{u}) := by
  let i := SSet.chainComplexMap ((smallSimplices U).preimage p).ι integral.{u}
  have : Projective integral.{u} :=
    (Projective.projective_iff_preservesEpimorphisms_coyoneda_obj _).mpr
      (Functor.PreservesEpimorphisms.of_iso AddCommGrpCat.coyonedaObjIsoForget.symm)
  have : ∀ n, Mono (i.f n) := mono_chains_f _ _
  refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_⟩
  have h := bijective_of_iteration i _ _ (hp.sd_small U)
    integral.{u} (fun k ↦ integralChain_mem
      (eventualImage _ _ _ (hp.sd_small U) integral.{u} k)
      (hp.simplex_small_after U hU hc)) (hp.affine.homotopy _) ((hp.smallAffine U).homotopy _) n
  rw [ConcreteCategory.isIso_iff_bijective]
  apply ((AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv.bijective_comp _).mp
  exact (Equiv.comp_bijective (rightComp integral (homologyMap i n))
    (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv).mpr h

end EtaleHomotopy.CartesianCover
