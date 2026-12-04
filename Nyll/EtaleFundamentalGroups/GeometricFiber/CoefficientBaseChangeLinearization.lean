/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Field.ULift

/-! # Linearization of a semilinear isomorphism over a prime field -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.FiniteEtale

section Semilinear

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (σ : L ≃ₐ[k] L)

/-- Composing a semilinear isomorphism with the actual inverse coefficient
automorphism gives an isomorphism over the original extended coefficient
field. The two original curves and coefficient projections are retained. -/
theorem semilinearIso_comp_coefficientBaseChangeIso_symm_over
    {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))
    (I : Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f ≅
      Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) g)
    (hI : I.hom ≫ Limits.pullback.fst _ g =
      Limits.pullback.fst _ f ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) :
    (I ≪≫ coefficientBaseChangeIso k L g σ.symm).hom ≫ Limits.pullback.fst _ g =
      Limits.pullback.fst _ f := by
  rw [Iso.trans_hom, Category.assoc, coefficientBaseChangeIso_hom_fst,
    ← Category.assoc, hI, Category.assoc, ← Spec.map_comp]
  have hσ : CommRingCat.ofHom σ.symm.toRingHom ≫ CommRingCat.ofHom σ.toRingHom =
      𝟙 (CommRingCat.of L) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact σ.apply_symm_apply a
  rw [hσ, Spec.map_id, Category.comp_id]

end Semilinear

/-- On an actual prime-field fiber every automorphism of the geometric
coefficient field fixes the original coefficients. Its inverse coefficient
automorphism therefore corrects the given semilinear isomorphism to an
isomorphism over that same geometric field. -/
theorem exists_linearized_primeField_baseChangeIso
    (p : ℕ) [Fact p.Prime]
    (L : Type u) [Field L] [Algebra (ULift.{u} (ZMod p)) L]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of (ULift.{u} (ZMod p))))
    (g : Y ⟶ Spec (.of (ULift.{u} (ZMod p)))) (σ : L ≃+* L)
    (I : Limits.pullback (Spec.map
        (CommRingCat.ofHom (algebraMap (ULift.{u} (ZMod p)) L))) f ≅
      Limits.pullback (Spec.map
        (CommRingCat.ofHom (algebraMap (ULift.{u} (ZMod p)) L))) g)
    (hI : I.hom ≫ Limits.pullback.fst _ g =
      Limits.pullback.fst _ f ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) :
    ∃ σ₀ : L ≃ₐ[ULift.{u} (ZMod p)] L, σ₀.toRingEquiv = σ ∧
      (I ≪≫ coefficientBaseChangeIso (ULift.{u} (ZMod p)) L g σ₀.symm).hom ≫
        Limits.pullback.fst _ g = Limits.pullback.fst _ f := by
  let a : ULift.{u} (ZMod p) →+* L := algebraMap (ULift.{u} (ZMod p)) L
  have hfix : σ.toRingHom.comp a = a := by
    apply RingHom.ext
    intro z
    have h : (σ.toRingHom.comp a).comp ULift.ringEquiv.symm.toRingHom =
        a.comp ULift.ringEquiv.symm.toRingHom := Subsingleton.elim _ _
    exact DFunLike.congr_fun h z.down
  let σ₀ : L ≃ₐ[ULift.{u} (ZMod p)] L :=
    { σ with commutes' := fun z => DFunLike.congr_fun hfix z }
  refine ⟨σ₀, rfl, ?_⟩
  exact semilinearIso_comp_coefficientBaseChangeIso_symm_over
    (ULift.{u} (ZMod p)) L f σ₀ g I hI

end AlgebraicGeometry.FiniteEtale
