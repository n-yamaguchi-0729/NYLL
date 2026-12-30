/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.Ext
import StacksFrontier.RingTheory.Descent.FaithfullyFlatModules

/-!
# Effective faithfully flat descent for an algebra datum

The equalizer subalgebra of a compatible algebra descent datum recovers the upstairs
algebra after base change. The overlap isomorphism supplies the coaction, and
`Module.Descent.Datum.isBaseChange` identifies the descended module after base change.
-/

@[expose] public section

universe u

open TensorProduct Algebra.TensorProduct

theorem Algebra.bijective_tensorProduct_equalizer_of_faithfullyFlat_of_descentDatum
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    [Module.FaithfullyFlat S S']
    (A' : Type u) [CommRing A'] [Algebra S A'] [Algebra S' A'] [IsScalarTower S S' A']
    (φ : A' ⊗[S] S' ≃ₐ[S] S' ⊗[S] A')
    (hφlin : φ.toAlgHom.comp
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S S' A') (AlgHom.id S S')) =
      Algebra.TensorProduct.map (AlgHom.id S S') (IsScalarTower.toAlgHom S S' A'))
    (hφcoc : (Algebra.TensorProduct.map (AlgHom.id S S') φ.toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' A' S').toAlgHom.comp
          (Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S'))) =
      (Algebra.TensorProduct.map (AlgHom.id S S')
        (Algebra.TensorProduct.comm S A' S').toAlgHom).comp
        ((Algebra.TensorProduct.assoc S S S S' A' S').toAlgHom.comp
          ((Algebra.TensorProduct.map φ.toAlgHom (AlgHom.id S S')).comp
            ((Algebra.TensorProduct.assoc S S S A' S' S').symm.toAlgHom.comp
              ((Algebra.TensorProduct.map (AlgHom.id S A')
                (Algebra.TensorProduct.comm S S' S').toAlgHom).comp
                (Algebra.TensorProduct.assoc S S S A' S' S').toAlgHom)))))
    :
    let A : Subalgebra S A' :=
      AlgHom.equalizer (φ.toAlgHom.comp (Algebra.TensorProduct.includeLeft : A' →ₐ[S] A' ⊗[S] S'))
        (Algebra.TensorProduct.includeRight : A' →ₐ[S] S' ⊗[S] A')
    Function.Bijective (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S S' A') A.val
      (fun s a => Commute.all (algebraMap S' A' s) (A.val a))) := by
  intro A
  let coaction : A' →ₐ[S'] S' ⊗[S] A' :=
    { (φ.toAlgHom.comp (Algebra.TensorProduct.includeLeft :
        A' →ₐ[S] A' ⊗[S] S')).toRingHom with
      commutes' s := by
        change φ (algebraMap S' A' s ⊗ₜ[S] (1 : S')) = s ⊗ₜ[S] (1 : A')
        simpa only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          IsScalarTower.coe_toAlgHom', map_one, AlgEquiv.toAlgHom_apply] using
          AlgHom.congr_fun hφlin (s ⊗ₜ[S] (1 : S')) }
  let δ := coaction.toLinearMap
  have hδ (a : A') : δ a = φ (a ⊗ₜ[S] (1 : S')) := rfl
  have hinjective : Function.Injective δ := by
    intro a b h
    have ht := φ.injective (show φ (a ⊗ₜ[S] (1 : S')) = φ (b ⊗ₜ[S] (1 : S')) from h)
    have hc := congrArg (fun z : A' ⊗[S] S' =>
      Module.Descent.counit S S' A' (Algebra.TensorProduct.comm S A' S' z)) ht
    simpa only [Algebra.TensorProduct.comm_tmul, Module.Descent.counit_tmul, one_smul] using hc
  -- Compare the two triple-overlap maps after the last factor is specialized to 1.
  have hleft (z : S' ⊗[S] A') :
      Algebra.TensorProduct.map (AlgHom.id S S') φ.toAlgHom
        (Algebra.TensorProduct.assoc S S S S' A' S' (z ⊗ₜ[S] (1 : S'))) =
      AlgebraTensorModule.lTensor S' S' (δ.restrictScalars S) z := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul s a => rfl
    | add x y hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
  have hright (z : S' ⊗[S] A') :
      Algebra.TensorProduct.map (AlgHom.id S S')
        (Algebra.TensorProduct.comm S A' S').toAlgHom
        (Algebra.TensorProduct.assoc S S S S' A' S' (z ⊗ₜ[S] (1 : S'))) =
      AlgebraTensorModule.lTensor S' S' (_root_.TensorProduct.mk S S' A' 1) z := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul s a => rfl
    | add x y hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
  have hcoassoc (a : A') :
      AlgebraTensorModule.lTensor S' S' (δ.restrictScalars S) (δ a) =
      AlgebraTensorModule.lTensor S' S' (_root_.TensorProduct.mk S S' A' 1) (δ a) := by
    have h := AlgHom.congr_fun hφcoc ((a ⊗ₜ[S] (1 : S')) ⊗ₜ[S] (1 : S'))
    simpa only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.assoc_tmul,
      Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.assoc_symm_tmul,
      ← hδ, hleft, hright] using h
  -- Applying the counit to the cocycle gives the counit identity by injectivity.
  have hcounit :
      Module.Descent.counit S S' (S' ⊗[S] A') ∘ₗ
        AlgebraTensorModule.lTensor S' S' (δ.restrictScalars S) =
      δ ∘ₗ Module.Descent.counit S S' A' := by
    refine AlgebraTensorModule.ext fun s a => ?_
    exact (δ.map_smul s a).symm
  let d : Module.Descent.Datum S S' A' :=
    { coaction := δ
      coassoc := hcoassoc
      counit_coaction a := by
        apply hinjective
        have h := congrArg (Module.Descent.counit S S' (S' ⊗[S] A')) (hcoassoc a)
        change
          (Module.Descent.counit S S' (S' ⊗[S] A') ∘ₗ
            AlgebraTensorModule.lTensor S' S' (δ.restrictScalars S)) (δ a) =
          (Module.Descent.counit S S' (S' ⊗[S] A') ∘ₗ
            AlgebraTensorModule.lTensor S' S' (_root_.TensorProduct.mk S S' A' 1)) (δ a) at h
        rw [hcounit, Module.Descent.counit_comp_lTensor_mk_one] at h
        exact h }
  have hd : d.descended = A.toSubmodule :=
    Submodule.ext fun a => d.mem_descended_iff (n := a)
  have hbc := d.isBaseChange
  rw [hd] at hbc
  let f : S' ⊗[S] ↥A →ₐ[S] A' :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom S S' A') A.val
      (fun s a => Commute.all (algebraMap S' A' s) (A.val a))
  have hf : f.toLinearMap = hbc.equiv.toLinearMap.restrictScalars S := by
    apply _root_.TensorProduct.ext'
    intro s a
    change algebraMap S' A' s * (a : A') = hbc.equiv (s ⊗ₜ[S] a)
    exact ((hbc.equiv_tmul s a).trans (Algebra.smul_def s (a : A'))).symm
  have he : (f : S' ⊗[S] ↥A → A') = hbc.equiv :=
    funext fun x => DFunLike.congr_fun hf x
  exact he.symm ▸ hbc.equiv.bijective
