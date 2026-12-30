/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RepresentationTheory.Intertwining
public import Nyll.JannsenWingberg.Lifting.CoinducedRestriction

/-!
# Restriction with projective finite-quotient coefficients

The finite right-translation representation surjects onto the given coefficient by a twisted
sum. Projectivity splits this surjection. Pullback along the actual quotient identifies the
right-translation coefficient with continuous open coinduction, so restriction is injective.
-/

public section

namespace JannsenWingberg

open CategoryTheory ContRepresentation ContinuousCohomology TopRep
open scoped BigOperators MonoidAlgebra Topology

section FiniteQuotient

variable {R Δ B : Type*} [CommRing R] [Group Δ] [AddCommGroup B] [Module R B]

private def rightTranslation : Representation R Δ (Δ → B) where
  toFun g :=
    { toFun := fun f x => f (x * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    change f (x * 1) = f x
    rw [mul_one]
  map_mul' g h := by
    ext f x
    change f (x * (g * h)) = f ((x * g) * h)
    rw [mul_assoc]

variable [Fintype Δ] (ρ : Representation R Δ B)

private noncomputable def translationSum :
    Representation.IntertwiningMap (rightTranslation (B := B)) ρ := by
  let f : (Δ → B) →ₗ[R] B :=
    { toFun := fun a => ∑ x, ρ x⁻¹ (a x)
      map_add' := fun a b => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum] }
  refine f.intertwiningMap_of_isIntertwiningMap rightTranslation ρ fun g a => ?_
  change (∑ x, ρ x⁻¹ (a (x * g))) = ρ g (∑ x, ρ x⁻¹ (a x))
  rw [map_sum]
  calc
    (∑ x, ρ x⁻¹ (a (x * g))) = ∑ x, ρ g (ρ (x * g)⁻¹ (a (x * g))) := by
      apply Finset.sum_congr rfl
      intro x _
      have h : g * (x * g)⁻¹ = x⁻¹ := by
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      have hρ := DFunLike.congr_fun (map_mul ρ g (x * g)⁻¹) (a (x * g))
      rw [h] at hρ
      exact hρ
    _ = ∑ x, ρ g (ρ x⁻¹ (a x)) := Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)

private theorem translationSum_surjective : Function.Surjective (translationSum ρ) := by
  classical
  intro b
  refine ⟨fun x => if x = 1 then b else 0, ?_⟩
  change (∑ x, ρ x⁻¹ (if x = 1 then b else 0)) = b
  rw [Finset.sum_eq_single 1]
  · rw [ite_eq_left rfl, inv_one, map_one, one_apply_eq_self]
  · intro x _ hx
    rw [ite_eq_right hx, map_zero]
  · exact fun h => (h (Finset.mem_univ 1)).elim

private theorem exists_translationSum_section [Module.Projective R[Δ] ρ.asModule] :
    ∃ i : Representation.IntertwiningMap ρ (rightTranslation (B := B)),
      ∀ b, translationSum ρ (i b) = b := by
  let τ : Representation R Δ (Δ → B) := rightTranslation
  let f := Representation.IntertwiningMap.equivLinearMapAsModule τ ρ (translationSum ρ)
  have hf : Function.Surjective f := translationSum_surjective ρ
  obtain ⟨i, hi⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨(Representation.IntertwiningMap.equivLinearMapAsModule ρ τ).symm i, fun b => ?_⟩
  exact DFunLike.congr_fun hi b

end FiniteQuotient

section Topological

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def discreteCoefficientHomOfAddHom {X Y : TopRep.{u} ℤ G} [DiscreteTopology X]
    (f : X →+ Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) : X ⟶ Y := by
  let : Module ℤ X := X.hV2
  let : Module ℤ Y := Y.hV2
  exact TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap :=
            { toAddHom := f
              map_smul' := fun z x => by
                rw [RingHom.id_apply]
                exact (congrArg f (int_smul_eq_zsmul X.hV2 z x)).trans
                  ((f.map_zsmul z x).trans (int_smul_eq_zsmul Y.hV2 z (f x)).symm) }
          cont := continuous_of_discreteTopology }
      isIntertwining' := fun g => ContinuousLinearMap.ext (hf g) }

variable [CompactSpace G]

/-- Degree-two restriction is injective for a discrete coefficient inflated from a projective
module over the group algebra of a finite quotient. The subgroup is the actual quotient kernel. -/
theorem openRestriction_two_injective_of_projective
    {Δ : Type u} [Group Δ] [TopologicalSpace Δ] [DiscreteTopology Δ] [Finite Δ]
    (U : OpenSubgroup G) (π : G →ₜ* Δ) (hπ : Function.Surjective π)
    (hU : U.toSubgroup = π.toMonoidHom.ker)
    {R : Type v} [CommRing R] (B : TopRep.{u} ℤ G) [DiscreteTopology B] [Module R B]
    (ρ : Representation R Δ B) [Module.Projective R[Δ] ρ.asModule]
    (hB : ∀ g b, B.ρ g b = ρ (π g) b) : Function.Injective (openRestriction B U 2) := by
  classical
  let : Fintype Δ := Fintype.ofFinite Δ
  let A := TopRep.res U.toSubgroup.subtype B
  let C := openCoinduced U A
  let : DiscreteTopology A := inferInstanceAs (DiscreteTopology B)
  have hKer (g : U) : π g.val = 1 := MonoidHom.mem_ker.mp (by rw [← hU]; exact g.property)
  have hTriv (g : U) (a : A) : A.ρ g a = a := by
    change B.ρ g.val a = a
    rw [hB, hKer, map_one, one_apply_eq_self]
  have hA : Continuous (fun ga : U × A => A.ρ ga.1 ga.2) :=
    continuous_snd.congr (fun ga => (hTriv ga.1 ga.2).symm)
  let : DiscreteTopology C := openCoinduced_discrete U A hA
  let pull (f : Δ → B) : C(G, A) := ⟨fun g => f (π g),
    continuous_of_discreteTopology.comp π.continuous_toFun⟩
  let toCoind : (Δ → B) →+ C :=
    { toFun := fun f => ⟨pull f, fun g h => by
        change f (π (g.val * h)) = A.ρ g (f (π h))
        rw [map_mul, hKer, one_mul, hTriv]⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi : Function.Injective toCoind := by
    intro f g h
    funext x
    obtain ⟨t, rfl⟩ := hπ x
    exact congrArg (fun k : C => k.val t) h
  have hs : Function.Surjective toCoind := by
    let t := Function.surjInv hπ
    have ht := Function.surjInv_eq hπ
    intro f
    use fun x => f.val (t x)
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    let u : U := ⟨g * (t (π g))⁻¹, by
      change g * (t (π g))⁻¹ ∈ U.toSubgroup
      rw [hU]
      apply MonoidHom.mem_ker.mpr
      change π (g * (t (π g))⁻¹) = 1
      rw [map_mul, map_inv, ht, mul_inv_cancel]⟩
    have hMul : u.val * t (π g) = g := inv_mul_cancel_right _ _
    have hf := f.property u (t (π g))
    change f.val (u.val * t (π g)) = A.ρ u (f.val (t (π g))) at hf
    rw [hMul, hTriv] at hf
    exact hf.symm
  let e := AddEquiv.ofBijective toCoind ⟨hi, hs⟩
  let τ : Representation R Δ (Δ → B) := rightTranslation
  have hEquiv (g : G) (a : Δ → B) : e (τ (π g) a) = C.ρ g (e a) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change a (π x * π g) = a (π (x * g))
    rw [map_mul]
  obtain ⟨j, hj⟩ := exists_translationSum_section ρ
  let f : B →+ C := e.toAddMonoidHom.comp j.toLinearMap.toAddMonoidHom
  let g : C →+ B := (translationSum ρ).toLinearMap.toAddMonoidHom.comp e.symm.toAddMonoidHom
  let F := discreteCoefficientHomOfAddHom f (fun k b => by
    change e (j (B.ρ k b)) = C.ρ k (e (j b))
    rw [hB, j.isIntertwining]
    exact hEquiv k (j b))
  let H := discreteCoefficientHomOfAddHom g (fun k c => by
    obtain ⟨a, rfl⟩ := e.surjective c
    change translationSum ρ (e.symm (C.ρ k (e a))) = B.ρ k (translationSum ρ (e.symm (e a)))
    rw [← hEquiv, e.symm_apply_apply, e.symm_apply_apply, (translationSum ρ).isIntertwining, hB])
  have h : F ≫ H = 𝟙 B := by
    let : Module ℤ B := B.hV2
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext (π₁ := B.ρ) (π₂ := B.ρ)
    apply ContinuousLinearMap.ext
    intro b
    change translationSum ρ (e.symm (e (j b))) = b
    rw [e.symm_apply_apply, hj]
  exact openRestriction_two_injective_of_coinduced_retract U A B F H h

end Topological

end JannsenWingberg
