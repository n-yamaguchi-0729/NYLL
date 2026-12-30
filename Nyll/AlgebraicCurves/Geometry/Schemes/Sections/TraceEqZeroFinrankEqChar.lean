/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Trace.Quotient
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Norm.Basic

/-! # Trace and the diagonal of a finite cover

In the tensor square the two copies of an element agree modulo
nilpotents. Taking trace over the first factor identifies its scalar
multiple by the rank with the original trace pulled up to the cover.
-/

public section
open CategoryTheory
open scoped TensorProduct
universe u

namespace AlgebraicGeometry

private theorem residue_covered {k A K : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra A K]
    [Algebra.FiniteType A K] : Function.Surjective (algebraMap A K) := by
  let : Algebra k K := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k K := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : Module.Finite k K := finite_of_finite_type_of_isJacobsonRing k K
  intro y
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := K)).surjective y
  exact ⟨algebraMap k A a, ha⟩

private theorem diagonal_nil {k A B : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [Algebra A B] [Module.Finite A B]
    (sep : ∀ I J : Ideal B, I.IsMaximal → J.IsMaximal →
      I.comap (algebraMap A B) = J.comap (algebraMap A B) → I = J)
    (b : B) : IsNilpotent ((1 : B) ⊗ₜ[A] b - algebraMap B (B ⊗[A] B) b) := by
  let T := B ⊗[A] B
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := A)
  apply mem_nilradical.mp
  change _ ∈ (⊥ : Ideal T).radical
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
  rintro m ⟨_, hm⟩
  let : Field (T ⧸ m) := Ideal.Quotient.field m
  have full : Function.Surjective (algebraMap A (T ⧸ m)) :=
    residue_covered (k := k)
  let l : B →ₐ[A] T ⧸ m := (Ideal.Quotient.mkₐ A m).comp Algebra.TensorProduct.includeLeft
  let r : B →ₐ[A] T ⧸ m := (Ideal.Quotient.mkₐ A m).comp Algebra.TensorProduct.includeRight
  have maximal (u : B →ₐ[A] T ⧸ m) : (RingHom.ker u.toRingHom).IsMaximal := by
    apply RingHom.ker_isMaximal_of_surjective
    intro z
    obtain ⟨a, ha⟩ := full z
    exact ⟨algebraMap A B a, (u.commutes a).trans ha⟩
  have same := sep _ _ (maximal l) (maximal r) (by
    ext a
    change l (algebraMap A B a) = 0 ↔ r (algebraMap A B a) = 0
    rw [l.commutes, r.commutes])
  obtain ⟨a, ha⟩ := full (l b)
  have mem : b - algebraMap A B a ∈ RingHom.ker l.toRingHom := by
    change l (b - algebraMap A B a) = 0
    rw [map_sub, l.commutes, ha, sub_self]
  rw [same] at mem
  change r (b - algebraMap A B a) = 0 at mem
  rw [map_sub, r.commutes, ha] at mem
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub]
  exact mem

private theorem trace_from_diagonal {A B : Type u} [CommRing A] [Nontrivial A]
    [CommRing B] [_root_.IsReduced B] [Nontrivial B] [Algebra A B] [Module.Free A B]
    [Module.Finite A B]
    (b : B) (nil : IsNilpotent ((1 : B) ⊗ₜ[A] b - algebraMap B (B ⊗[A] B) b))
    (rank : (Module.finrank A B : B) = 0) :
    Algebra.trace A B b = 0 := by
  have vanishing := (Algebra.isNilpotent_trace_of_isNilpotent (R := B) nil).eq_zero
  rw [map_sub, Algebra.trace_algebraMap, Module.finrank_baseChange, nsmul_eq_mul,
    rank, zero_mul, sub_zero, Algebra.trace_apply, ← Algebra.baseChange_lmul,
    LinearMap.trace_baseChange, ← Algebra.trace_apply] at vanishing
  exact FaithfulSMul.algebraMap_injective A B
    (vanishing.trans (map_zero (algebraMap A B)).symm)

theorem trace_eq_zero_of_finrank_eq_char_of_forall_isClosed_eq
    {κ : Type u} [Field κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP κ p]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (fY : Y ⟶ Spec (CommRingCat.of κ)) [LocallyOfFiniteType fY]
    (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (hrk : ∀ y, f.finrank y = p)
    (hinj : ∀ x₁ x₂ : X, IsClosed ({x₁} : Set X) → IsClosed ({x₂} : Set X) → f.base x₁ = f.base x₂
      → x₁ = x₂)
    (U : Y.Opens) (hU : IsAffineOpen U) :
    let := (f.app U).hom.toAlgebra
    ∀ [Module.Free Γ(Y, U) Γ(X, f ⁻¹ᵁ U)] [Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U)],
      Algebra.trace Γ(Y, U) Γ(X, f ⁻¹ᵁ U) = 0 := by
  intros
  let A : Type u := Γ(Y, U)
  let B : Type u := Γ(X, f ⁻¹ᵁ U)
  let : Algebra A B := (f.app U).hom.toAlgebra
  let γ := (Scheme.ΓSpecIso (CommRingCat.of κ)).inv
  let : Algebra κ A := (γ ≫ fY.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType κ A :=
    (fY.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (RingHom.FiniteType.of_surjective γ.hom (ConcreteCategory.bijective_of_isIso γ).surjective)
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (f ≫ fY)
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  have square : IsPullback hV.fromSpec (Spec.map (f.app U)) f hU.fromSpec :=
    (IsOpenImmersion.isPullback (Spec.map (f.app U)) hV.fromSpec hU.fromSpec f
      (by rw [Scheme.Hom.app_eq_appLE]; exact (hU.SpecMap_appLE_fromSpec f hV le_rfl).symm)
      (by rw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec])).flip
  rcases subsingleton_or_nontrivial A with trivial | nontrivial
  · have : Subsingleton B := Module.subsingleton A B
    exact Subsingleton.elim _ _
  obtain ⟨z⟩ := (inferInstance : Nonempty (Spec Γ(Y, U)))
  have rank := Scheme.Hom.finrank_SpecMap_algebraMap A B z
  rw [Module.rankAtStalk_eq_finrank_of_free,
    show CommRingCat.ofHom (algebraMap A B) = f.app U from CommRingCat.ofHom_hom _,
    Scheme.Hom.finrank_of_isPullback _ _ _ _ square z, hrk] at rank
  have dim : Module.finrank A B = p := by exact_mod_cast rank.symm
  have : Nontrivial B := Module.nontrivial_of_finrank_pos (R := A)
    (by rw [dim]; exact (Fact.out : p.Prime).pos)
  have cast : (Module.finrank A B : B) = 0 := by
    rw [dim, ← map_natCast (algebraMap A B), ← map_natCast (algebraMap κ A),
      CharP.cast_eq_zero, map_zero, map_zero]
  ext b
  refine trace_from_diagonal (A := A) (B := B) b ?_ cast
  refine diagonal_nil (k := κ) (A := A) (B := B) ?_ b
  intro I J hi hj e
  let zi : Spec Γ(X, V) := ⟨I, hi.isPrime⟩
  let zj : Spec Γ(X, V) := ⟨J, hj.isPrime⟩
  have closed (w : Spec Γ(X, V)) (hw : w.asIdeal.IsMaximal) :
      IsClosed ({hV.fromSpec w} : Set X) := by
    change w ∈ hV.fromSpec.base ⁻¹' closedPoints X
    rw [hV.fromSpec.isOpenEmbedding.preimage_closedPoints]
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal w).mpr hw
  have agree : Spec.map (f.app U) zi = Spec.map (f.app U) zj := PrimeSpectrum.ext e
  have eq : f (hV.fromSpec zi) = f (hV.fromSpec zj) := by
    change (hV.fromSpec ≫ f) zi = (hV.fromSpec ≫ f) zj
    rw [square.w, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, agree]
  have eq' : zi = zj := hV.fromSpec.isOpenEmbedding.injective
    (hinj _ _ (closed zi hi) (closed zj hj) eq)
  exact congrArg (fun w : Spec Γ(X, V) => w.asIdeal) eq'

end AlgebraicGeometry
