/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Order.SupIndep

/-! # Grading and scalar extension on a homogeneous subalgebra

The ambient projections restrict to pairwise orthogonal projections on the
subalgebra. The universal property of scalar extension passes to each summand.
-/

@[expose] public section

open TensorProduct DirectSum

universe u

namespace SchemeTheory.GradedSubalgebra

variable {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
  (A' : Type u) [CommRing A'] [Algebra S A'] [Algebra S' A'] [IsScalarTower S S' A']
  (𝒜' : ℕ → Submodule S' A') [GradedAlgebra 𝒜']
  (A : Subalgebra S A')

/-- The preimage of the degree-`n` submodule. -/
def 𝒜 (n : ℕ) : Submodule S A := ((𝒜' n).restrictScalars S).comap A.val.toLinearMap

local instance gradedMonoid : SetLike.GradedMonoid (𝒜 S' A' 𝒜' A) where
  one_mem := SetLike.one_mem_graded 𝒜'
  mul_mem := fun i j a b ha hb =>
    show (a : A') * (b : A') ∈ 𝒜' (i + j) from
      SetLike.mul_mem_graded (show (a : A') ∈ 𝒜' i from ha) (show (b : A') ∈ 𝒜' j from hb)

variable (stable : ∀ a ∈ A, ∀ n : ℕ, (DirectSum.decompose 𝒜' a n : A') ∈ A)

private noncomputable def project (n : ℕ) : A →ₗ[S] 𝒜 S' A' 𝒜' A n :=
  let p := ((GradedAlgebra.proj 𝒜' n).restrictScalars S).comp A.val.toLinearMap
  let g : A →ₗ[S] A := p.codRestrict A.toSubmodule (fun a => by
    change GradedAlgebra.proj 𝒜' n (a : A') ∈ A
    rw [GradedAlgebra.proj_apply]
    exact stable _ a.property n)
  g.codRestrict _ fun a => by
    change GradedAlgebra.proj 𝒜' n (a : A') ∈ 𝒜' n
    rw [GradedAlgebra.proj_apply]
    exact (DirectSum.decompose 𝒜' (a : A') n).property

include stable in
private theorem direct : DirectSum.IsInternal (𝒜 S' A' 𝒜' A) := by
  classical
  let pieces := 𝒜 S' A' 𝒜' A
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · apply iSupIndep_def.mpr
    intro i
    let p := project S' A' 𝒜' A stable i
    have kill : (⨆ j, ⨆ (_ : j ≠ i), pieces j) ≤ LinearMap.ker p := by
      refine iSup_le fun j => iSup_le fun hji => ?_
      intro a ha
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      apply Subtype.ext
      change GradedAlgebra.proj 𝒜' i (a : A') = 0
      rw [GradedAlgebra.proj_apply]
      exact DirectSum.decompose_of_mem_ne 𝒜' (show (a : A') ∈ 𝒜' j from ha) hji
    apply Submodule.disjoint_def.mpr
    intro a ha other
    have zero := LinearMap.mem_ker.mp (kill other)
    have hz : GradedAlgebra.proj 𝒜' i (a : A') = 0 :=
      congrArg (fun z : pieces i => ((z : A) : A')) zero
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜'
      (show (a : A') ∈ 𝒜' i from ha)] at hz
    exact Subtype.ext hz
  · apply top_unique
    intro a _
    let F := (DirectSum.decompose 𝒜' (a : A')).support
    let piece (n : ℕ) : A := ⟨DirectSum.decompose 𝒜' (a : A') n, stable _ a.property n⟩
    have sum : ∑ n ∈ F, piece n = a := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact DirectSum.sum_support_decompose 𝒜' (a : A')
    rw [← sum]
    exact Submodule.sum_mem _ fun n _ =>
      (le_iSup pieces n) (show piece n ∈ pieces n from (DirectSum.decompose 𝒜' (a : A') n).property)

private abbrev pieceMap (n : ℕ) : 𝒜 S' A' 𝒜' A n →ₗ[S] (𝒜' n).restrictScalars S :=
  A.val.toLinearMap.restrict (p := 𝒜 S' A' 𝒜' A n) (q := (𝒜' n).restrictScalars S) (fun _ h => h)

include stable in
private theorem scalarExtension (total : IsBaseChange S' A.val.toLinearMap) (n : ℕ) :
    IsBaseChange S' (pieceMap S' A' 𝒜' A n) := by
  let p := project S' A' 𝒜' A stable n
  let q : A' →ₗ[S'] 𝒜' n := (GradedAlgebra.proj 𝒜' n).codRestrict _ fun a => by
    rw [GradedAlgebra.proj_apply]
    exact (DirectSum.decompose 𝒜' a n).property
  have fixed (b : 𝒜' n) : q b = b := by
    apply Subtype.ext
    change GradedAlgebra.proj 𝒜' n (b : A') = b
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜' b.property]
  apply IsBaseChange.of_lift_unique
  intro Q _ _ _ _ g
  let extend := total.lift (g.comp p)
  refine ⟨extend.comp (𝒜' n).subtype, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    have retracted : p x = x := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun b : 𝒜' n => (b : A')) (fixed (pieceMap S' A' 𝒜' A n x))
    change total.lift (g.comp p) (A.val.toLinearMap x) = g x
    rw [total.lift_eq, LinearMap.comp_apply, retracted]
  · intro f hf
    have unique : f.comp q = extend := by
      apply total.algHom_ext
      intro a
      change f (q (a : A')) = total.lift (g.comp p) (A.val.toLinearMap a)
      rw [total.lift_eq]
      exact LinearMap.congr_fun hf (p a)
    apply LinearMap.ext
    intro b
    have value := LinearMap.congr_fun unique (b : A')
    erw [LinearMap.comp_apply, fixed] at value
    exact value

end SchemeTheory.GradedSubalgebra

/-- If the positive-degree images span the target components, the image of the irrelevant ideal
contains the target irrelevant ideal. -/
theorem HomogeneousIdeal.irrelevant_le_map_of_forall_le_span_image
    {S : Type u} [CommRing S] {S' : Type u} [CommRing S']
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (R' : Type u) [CommRing R'] [Algebra S' R'] (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ϑ : R →+* R') (hϑdeg : ∀ n, ∀ x ∈ 𝓡 n, ϑ x ∈ 𝓡' n)
    (hspan : ∀ n, 0 < n → 𝓡' n ≤ Submodule.span S' (ϑ '' (𝓡 n : Set R))) :
    HomogeneousIdeal.irrelevant 𝓡' ≤
      (HomogeneousIdeal.irrelevant 𝓡).map
        ({ ϑ with map_mem := fun h => hϑdeg _ _ h } : 𝓡 →+*ᵍ 𝓡') := by
  let f : 𝓡 →+*ᵍ 𝓡' := { ϑ with map_mem := fun h => hϑdeg _ _ h }
  change HomogeneousIdeal.irrelevant 𝓡' ≤ (HomogeneousIdeal.irrelevant 𝓡).map f
  refine (HomogeneousIdeal.irrelevant_le 𝓡').2 fun n hn x hx => ?_
  change x ∈ ((HomogeneousIdeal.irrelevant 𝓡).map f).toIdeal
  rw [HomogeneousIdeal.toIdeal_map]
  let target : Submodule S' R' := ((HomogeneousIdeal.irrelevant 𝓡).toIdeal.map ϑ).restrictScalars S'
  have hle : Submodule.span S' (ϑ '' (𝓡 n : Set R)) ≤ target := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    exact Ideal.mem_map_of_mem ϑ (HomogeneousIdeal.mem_irrelevant_of_mem 𝓡 hn hr)
  exact hle (hspan n hn hx)

open SchemeTheory.GradedSubalgebra in
/-- A subalgebra closed under homogeneous components inherits a grading. If scalar
extension recovers the full algebra, each degree is also obtained by base change. -/
theorem Subalgebra.exists_gradedAlgebra_isBaseChange_of_bijective_of_decompose_mem
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    (A' : Type u) [CommRing A'] [Algebra S A'] [Algebra S' A'] [IsScalarTower S S' A']
    (𝒜' : ℕ → Submodule S' A') [GradedAlgebra 𝒜']
    (A : Subalgebra S A')
    (hbij : Function.Bijective
      (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S S' A') A.val
        (fun _ _ => Commute.all _ _)))
    (hhom : ∀ a ∈ A, ∀ n : ℕ, (DirectSum.decompose 𝒜' a n : A') ∈ A) :
    ∃ (𝒜 : ℕ → Submodule S A) (_ : GradedAlgebra 𝒜) (h𝒜 : ∀ n, ∀ a ∈ 𝒜 n, A.val a ∈ 𝒜' n),
      (∀ (n : ℕ) (a : A), (a : A') ∈ 𝒜' n → a ∈ 𝒜 n) ∧
      (∀ n, IsBaseChange S' ((A.val.toLinearMap.restrict (p := 𝒜 n)
        (q := (𝒜' n).restrictScalars S) (h𝒜 n))
        : 𝒜 n →ₗ[S] (𝒜' n).restrictScalars S)) ∧
      HomogeneousIdeal.irrelevant 𝒜' ≤
        (HomogeneousIdeal.irrelevant 𝒜).map
          ({ A.val.toRingHom with map_mem := fun h => h𝒜 _ _ h } : 𝒜 →+*ᵍ 𝒜') := by
  classical
  let pieces := 𝒜 S' A' 𝒜' A
  let : SetLike.GradedMonoid pieces := gradedMonoid S' A' 𝒜' A
  let grading : GradedAlgebra pieces :=
    { (direct S' A' 𝒜' A hhom).chooseDecomposition with }
  let H : S' ⊗[S] A →ₗ[S'] A' := A.val.toLinearMap.liftBaseChange S'
  let G := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S S' A') A.val
    (fun _ _ => Commute.all _ _)
  have agree : ⇑H = ⇑G := by
    funext z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s a =>
      simp only [H, G, Algebra.TensorProduct.lift_tmul, LinearMap.liftBaseChange_tmul,
        AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply, Algebra.smul_def]
  have bij : Function.Bijective H := agree.symm ▸ (show Function.Bijective G from hbij)
  have total : IsBaseChange S' A.val.toLinearMap := by
    refine IsBaseChange.of_equiv (LinearEquiv.ofBijective H bij) fun a => ?_
    rw [LinearEquiv.ofBijective_apply]
    simp only [H, LinearMap.liftBaseChange_tmul, one_smul]
  refine ⟨pieces, grading, fun _ _ h => h, fun _ _ h => h,
    scalarExtension S' A' 𝒜' A hhom total, ?_⟩
  apply HomogeneousIdeal.irrelevant_le_map_of_forall_le_span_image
  intro n _ x hx
  let W := Submodule.span S' (A.val.toRingHom '' (pieces n : Set A))
  have projected (z : S' ⊗[S] A) : GradedAlgebra.proj 𝒜' n (H z) ∈ W := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add]; exact W.add_mem hx hy
    | tmul s a =>
      rw [show H (s ⊗ₜ[S] a) = s • (a : A') from LinearMap.liftBaseChange_tmul ..,
        map_smul, GradedAlgebra.proj_apply]
      exact W.smul_mem s (Submodule.subset_span
        ⟨⟨DirectSum.decompose 𝒜' (a : A') n, hhom _ a.property n⟩,
          (DirectSum.decompose 𝒜' (a : A') n).property, rfl⟩)
  obtain ⟨z, hz⟩ := bij.surjective x
  have member := projected z
  rw [hz, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜' hx] at member
  exact member
