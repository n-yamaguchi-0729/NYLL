/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyExt
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LevelChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.CompactSupportFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ProperSmoothCurveNoetherian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoverDeckPerfect
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.TorsionCompactSupportFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionCoefficientsDirectSums

/-!
# Finite compactly supported cohomology inside a compactification

Use constructibility of the constant sheaf, finiteness for a torsion
sheaf on a separated finite type scheme over an algebraically closed
field, and the comparison with Yoneda Ext. No properness assumption on
the original scheme is needed here.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor

namespace EtaleCohomology.Duality

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime]
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (j : CompactificationOf (Over.mk p))

private theorem finite_compactSupport_level (m i : ℕ) :
    let N := ℓ ^ m
    Finite (Ext.{u + 1} (unitSheaf (X := j.space) N)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod N) j.immersion).obj
        (unitSheaf (X := X) N)) i) := by
  let B := BigEtaleSite.containing X
  let Xb : B.Scheme := ⟨X, BigEtaleSite.contains_containing _⟩
  let N := ℓ ^ m
  let M := unitSheaf (X := X) N
  have : NeZero N := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hc : IsBigSiteConstructibleEtaleModule B Xb (ZMod N) M :=
    isBigSiteConstructibleEtaleModule_constantSheaf B Xb (ZMod N)
  have ht : IsTorsionEtaleModule (ZMod N) X M :=
    torsionSheafProperty_etaleModuleForget_obj_of_natCast_eq_zero
      (ZMod N) N (NeZero.pos N) (ZMod.natCast_self _) X M
  have hf := TorsionModules.module_finite_compactlySupportedCohomologyGroup_zmod
    B Xb p j ℓ m (fun _ _ f _ _ _ hdim _ r _ q =>
      isConstructibleEtaleModule_rightDerivedConstantUnit_of_isNoetherian _ f hdim r q)
    M hc ht i
  let e :=
    (compactlySupportedCohomologyGroupSingleIsoExt (ZMod N) k p j M i).addCommGroupIsoToAddEquiv
  have : Finite ((compactlySupportedCohomologyGroup.{u, 0} k p j (ZMod N) (i : ℤ)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj M)) :=
    Module.finite_of_finite (ZMod N)
  exact Finite.of_equiv _ e.toEquiv

/-- Yoneda cohomology with compact support is finite over the prime field. -/
theorem finite_compactSupport_mod (i : ℕ) :
    Finite (Ext.{u + 1} (unitSheaf (X := j.space) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) j.immersion).obj
        (unitSheaf (X := X) ℓ)) i) := by
  let A (N : ℕ) := Finite (Ext.{u + 1} (unitSheaf (X := j.space) N)
    ((etaleModuleExtensionByZero.{u, 0} (ZMod N) j.immersion).obj (unitSheaf (X := X) N)) i)
  exact (congrArg A (pow_one ℓ)).mp (finite_compactSupport_level ℓ p j 1 i)

end EtaleCohomology.Duality
