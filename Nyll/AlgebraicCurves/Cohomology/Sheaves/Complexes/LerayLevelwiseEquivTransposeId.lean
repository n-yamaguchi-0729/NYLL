/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayBicomplex
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayDoubleComplex

/-! # Switching the two covers over the identity -/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf.Leray

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R))
  (P Q : X.OrderedAffineCover)

theorem swapOpen {a b : ℕ} (σ : P.Idx a) (τ : Q.Idx b) :
    biOpen (𝟙 X) P Q a b σ τ = biOpen (𝟙 X) Q P b a τ σ := by
  rw [biOpen, biOpen, Scheme.Hom.id_preimage, Scheme.Hom.id_preimage, inf_comm]

/-- Interchange the two covers and the cochain degrees. -/
def swapCovers (a b : ℕ) : biC (𝟙 X) π Q P a b ≃ₗ[R] biC (𝟙 X) π P Q b a :=
  let _ := Scheme.OrderedAffineCoverOf.moduleSections (𝟙 X ≫ π)
  (biC_uncurry' (𝟙 X) π Q P a b).trans
    ((LinearEquiv.piCongrRight fun σ : P.Idx b =>
      LinearEquiv.piCongrRight fun τ : Q.Idx a =>
        Scheme.OrderedAffineCoverOf.resEquivOfEq (𝟙 X ≫ π) (swapOpen P Q σ τ)).trans
      (biC_uncurry (𝟙 X) π P Q b a).symm)

theorem swapCovers_apply (a b : ℕ) (x : biC (𝟙 X) π Q P a b) (σ : P.Idx b) (τ : Q.Idx a) :
    swapCovers π P Q a b x (σ, τ) =
      (X.presheaf.map (homOfLE (swapOpen P Q σ τ).le).op).hom (x (τ, σ)) := rfl

private theorem commute {U V W T : X.Opens} (i : T ≤ U) (j : U ≤ W)
    (k : T ≤ V) (l : V ≤ W) (s : Γ(X, W)) :
    (X.presheaf.map (homOfLE i).op).hom ((X.presheaf.map (homOfLE j).op).hom s) =
      (X.presheaf.map (homOfLE k).op).hom ((X.presheaf.map (homOfLE l).op).hom s) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  rfl

end

theorem exists_levelwise_equiv_transpose_id
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of R))
    (𝔓 𝒲 : X.OrderedAffineCover) :
    ∃ e : ∀ p q : ℕ, (OModulePresheaf.Leray.LerayDblCpx (𝟙 X) π 𝒲 𝔓).C p q ≃ₗ[R]
        (DoubleComplex.transpose (OModulePresheaf.Leray.LerayDblCpx (𝟙 X) π 𝔓 𝒲)).C p q,
      (∀ (p q : ℕ) (x : (OModulePresheaf.Leray.LerayDblCpx (𝟙 X) π 𝒲 𝔓).C p q),
        e (p + 1) q ((OModulePresheaf.Leray.LerayDblCpx (𝟙 X) π 𝒲 𝔓).dH p q x) =
          (DoubleComplex.transpose (OModulePresheaf.Leray.LerayDblCpx (𝟙 X) π 𝔓 𝒲)).dH p q
            (e p q x)) ∧
      (∀ (p q : ℕ) (x : (OModulePresheaf.Leray.LerayDblCpx (𝟙 X) π 𝒲 𝔓).C p q),
        e p (q + 1) ((OModulePresheaf.Leray.LerayDblCpx (𝟙 X) π 𝒲 𝔓).dV p q x) =
          (DoubleComplex.transpose (OModulePresheaf.Leray.LerayDblCpx (𝟙 X) π 𝔓 𝒲)).dV p q
            (e p q x)) ∧
      ∀ (p q : ℕ) (x : (OModulePresheaf.Leray.LerayDblCpx (𝟙 X) π 𝒲 𝔓).C p q)
          (σ : 𝔓.Idx q) (τ : 𝒲.Idx p),
        (e p q x : OModulePresheaf.Leray.biC (𝟙 X) π 𝔓 𝒲 q p) (σ, τ) =
          (X.presheaf.map (homOfLE (le_inf
              (inf_le_right.trans (Scheme.Hom.id_preimage (𝔓.inter σ)).le)
              ((Scheme.Hom.id_preimage (𝒲.inter τ)).ge.trans' inf_le_left) :
            OModulePresheaf.Leray.biOpen (𝟙 X) 𝔓 𝒲 q p σ τ ≤
              OModulePresheaf.Leray.biOpen (𝟙 X) 𝒲 𝔓 p q τ σ)).op).hom
            (x (τ, σ)) := by
  refine ⟨swapCovers π 𝔓 𝒲, ?_, ?_, fun _ _ _ _ _ => rfl⟩
  · intro a b x
    change swapCovers π 𝔓 𝒲 (a + 1) b (dH (𝟙 X) π 𝒲 𝔓 a b x) =
      dV (𝟙 X) π 𝔓 𝒲 b a (swapCovers π 𝔓 𝒲 a b x)
    funext st
    obtain ⟨σ, τ⟩ := st
    erw [swapCovers_apply, dH_apply', dV_apply', map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [map_zsmul, swapCovers_apply]
    apply congrArg (((-1 : ℤ) ^ j.val) • ·)
    apply commute
  · intro a b x
    change swapCovers π 𝔓 𝒲 a (b + 1) (dV (𝟙 X) π 𝒲 𝔓 a b x) =
      dH (𝟙 X) π 𝔓 𝒲 b a (swapCovers π 𝔓 𝒲 a b x)
    funext st
    obtain ⟨σ, τ⟩ := st
    erw [swapCovers_apply, dV_apply', dH_apply', map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [map_zsmul, swapCovers_apply]
    apply congrArg (((-1 : ℤ) ^ j.val) • ·)
    apply commute

end AlgebraicGeometry.OModulePresheaf.Leray
