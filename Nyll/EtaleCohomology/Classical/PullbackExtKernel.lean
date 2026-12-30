/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.CupPullback
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Pullback kernels for the constant coefficient unit

Conjugating an extension by the constant sheaf comparison isomorphism
does not affect vanishing of the pullback.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Stacks.ExtAdjunction

namespace EtaleCohomology.Classical

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- A cohomology class with zero pullback has zero inverse image as an
extension of the constant module sheaf. -/
theorem pullback_ext_eq_zero (R : Type u) [CommRing R] (a : ℕ)
    (x : etaleCohomology X R ((constantSheaf X.smallEtaleTopology
      (ModuleCat.{u} R)).obj (ModuleCat.of R R)) a)
    (hx : etaleConstantCohomologyPullbackMap f R (ModuleCat.of R R) a x = 0) :
    let A := (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)
    ((etaleConstantModuleExtCohomologyEquiv X R A a).symm x).mapExactFunctor
      (etalePullback f R) = (0 : Ext.{u} _ _ a) := by
  let A := (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  let B := (constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  let L := etalePullback f R
  let e : L.obj A ≅ B := (etalePullbackConstantIso f R).app (ModuleCat.of R R)
  let EX : Ext.{u} A A a ≃ₗ[R] etaleCohomology X R A a :=
    etaleConstantModuleExtCohomologyEquiv X R A a
  let EY : Ext.{u} B B a ≃ₗ[R] etaleCohomology Y R B a :=
    etaleConstantModuleExtCohomologyEquiv Y R B a
  let α := EX.symm x
  have he : EY (((Ext.mk₀ e.inv).comp (α.mapExactFunctor L) (zero_add a)).comp
      (Ext.mk₀ e.hom) (add_zero a)) = etaleConstantCohomologyPullbackMap f R
        (ModuleCat.of R R) a x := by
    have hn := etaleConstantModuleExtCohomologyEquiv_naturality Y R e.hom a
      ((Ext.mk₀ e.inv).comp (α.mapExactFunctor L) (zero_add a))
    have hp := etaleConstantModuleExtCohomologyEquiv_pullback f R A a α
    exact hn.trans ((congrArg (fun z : etaleCohomology Y R (L.obj A) a =>
      Classical.cohomologyMap e.hom a z) hp).trans
        (congrArg (fun z : etaleCohomology X R A a =>
          etaleConstantCohomologyPullbackMap f R (ModuleCat.of R R) a z)
          (EX.apply_symm_apply x)))
  apply (precomp_mk₀_bijective_of_isIso (Z := L.obj A) e.inv a).injective
  apply (postcomp_mk₀_bijective_of_isIso (X := B) e.hom a).injective
  apply EY.injective
  rw [map_zero, map_zero, map_zero]
  exact he.trans hx

end EtaleCohomology.Classical
