/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AffineVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleExtForgetPullback

/-!
# Artin vanishing for module-valued étale sheaves

The ordinary factor of the duality pairing is expressed as Ext out of the
unit sheaf. The étale forgetful comparison identifies it with the cohomology
of the underlying abelian sheaf, even for nonconstant coefficients.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections

namespace EtaleCohomology.Duality

attribute [local instance high] ConstantTransport.hasExt_sheaf_smallEtaleTopology

/-- The ordinary Ext factor in étale duality vanishes above the dimension of
an affine scheme locally of finite type over a separably closed field. -/
theorem subsingleton_ext_of_isAffine {K : Type u} [Field K] [IsSepClosed K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [IsAffine X]
    {d i : ℕ} (hd : topologicalKrullDim X ≤ d) (hi : d < i)
    {N : ℕ} (hN : 0 < N) (G : EtaleModules.{u, 0} (ZMod N) X) :
    Subsingleton (Ext.{u + 1} (constantModuleSheaf (ZMod N) X.smallEtaleTopology) G i) := by
  have : Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian X (ZMod N)).obj G) i) := by
    refine Classical.isTorsionVanishingBound_of_isAffine f hd hN _ ?_ i (by exact_mod_cast hi)
    intro V x
    have hx (M : ModuleCat.{u + 1} (ZMod N)) (y : M) : N • y = 0 :=
      ZModModule.char_nsmul_eq_zero N y
    exact hx (G.obj.obj (Opposite.op V)) x
  exact (extForgetSheafHAddEquiv (ZMod N) X G i).toEquiv.subsingleton

end EtaleCohomology.Duality
