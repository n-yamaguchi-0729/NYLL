/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.ProperFiniteness
import Nyll.EtaleCohomology.Duality.CompactFiniteness
import Nyll.EtaleCohomology.Classical.AdicProjection
import Nyll.EtaleCohomology.Classical.ConstantModuleComparison
import Nyll.EtaleCohomology.Classical.FiniteComponentCohomology
import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurveCupProductLevel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityFibrationStepProof
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finiteness on a smooth separated scheme of finite type

For a smooth connected scheme the prime-field perfect pairing identifies
the additive dual of ordinary cohomology with compactly supported
cohomology. The latter is finite, so evaluation embeds the former
cohomology group into a finite set. Pass to all prime powers and all
components. This applies to the nonproper total space of a pencil.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace
open Stacks.ExtAdjunction Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
open EtaleCohomology.Classical

namespace EtaleCohomology.Duality

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem finite_of_dual_linear {V : Type*} [AddCommGroup V] [Module (ZMod ℓ) V]
    [Finite (V →+ ZMod ℓ)] : Finite V := by
  have hD : Finite (Module.Dual (ZMod ℓ) V) :=
    Finite.of_equiv (V →+ ZMod ℓ)
      (AddMonoidHom.toZModLinearMapEquiv (M := V) (M₁ := ZMod ℓ) ℓ).toEquiv
  refine Finite.of_injective (fun x : V => fun f : Module.Dual (ZMod ℓ) V => f x) ?_
  intro x y he
  apply Module.eval_apply_injective (ZMod ℓ)
  exact LinearMap.ext (fun f => congrFun he f)

private theorem finite_of_dual {V : Type*} [AddCommGroup V] (h : ∀ x : V, ℓ • x = 0)
    [Finite (V →+ ZMod ℓ)] : Finite V := by
  let : Module (ZMod ℓ) V := AddCommGroup.zmodModule h
  exact finite_of_dual_linear (ℓ := ℓ)

variable {k : Type u} [Field k] [IsAlgClosed k] (hℓ : IsUnit (ℓ : k))
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsSeparated p] [QuasiCompact p] [Smooth p]

include hℓ p

private theorem finite_ext_of_smooth [ConnectedSpace X] [IsNoetherian X] (i : ℕ) :
    Finite (Ext.{u + 1} (unitSheaf (X := X) ℓ) (unitSheaf (X := X) ℓ) i) := by
  have : IrreducibleSpace X := irreducibleSpace_of_smooth_of_connectedSpace p
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace p
  obtain ⟨j, hj⟩ := exists_compactification_topologicalKrullDim_le d p
  obtain ⟨t, hp, hv⟩ := exists_perfectTrace_of_smooth hℓ d p j hj
  let O := unitSheaf (X := X) ℓ
  let E := etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) j.immersion
  let J := E.obj O
  have : Finite (Ext.{u + 1} J J i) := by
    rcases le_or_gt i (2 * d) with hi | hi
    · have := finite_compactSupport_mod ℓ p j (2 * d - i)
      have : Finite (Ext.{u + 1} J J i →+ ZMod ℓ) :=
        Finite.of_surjective _ (hp (2 * d - i) i (by omega)).surjective
      have hJ : ℓ • 𝟙 J = 0 := by
        have h := congrArg E.map (LevelChange.nsmul_id_unitSheaf (N := ℓ) X)
        rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
        exact h
      exact finite_of_dual (ℓ := ℓ) (LevelChange.nsmul_eq_zero_of_nsmul_id hJ)
    · have : Subsingleton (Ext.{u + 1} J J i) := hv i hi
      infer_instance
  exact Finite.of_injective _
    (mapExtAddHom_bijective (etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ) j.immersion) O O i).1

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

private theorem finite_mod_connected [ConnectedSpace X] [IsNoetherian X] (i : ℕ) :
    Finite (finiteLevelCohomology X ℓ 0 i) := by
  have := finite_ext_of_smooth hℓ p i
  have he := constantModuleExtAddEquiv (ZMod ℓ) X i
  have hN (N : ℕ) (hN : N = ℓ) :
      Finite (Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} (ZMod N)))) i) := by
    subst N
    exact Finite.of_equiv _ he.toEquiv
  exact hN (ℓ ^ (0 + 1)) (pow_one ℓ)

/-- Finiteness of ordinary cohomology at any cyclic level. The scheme
may have arbitrarily many components subject to quasi-compactness. -/
theorem finite_finiteLevelCohomology_of_smooth (r i : ℕ) :
    Finite (finiteLevelCohomology X ℓ r i) := by
  have : CompactSpace X := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ isCompact_univ⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := ⟨⟩
  let hd := fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field p x).1
  let : Fintype (irreducibleComponents X) := X.irreducibleComponentsFintype
  have (Z : irreducibleComponents X) :
      Finite (finiteLevelCohomology (reducedIrreducibleComponentEtale X hd Z).left ℓ r i) := by
    let Y := X.reducedIrreducibleComponent Z.val Z.property
    let j : Y ⟶ X := X.reducedIrreducibleComponentι Z.val Z.property
    have : IsOpenImmersion j :=
      X.reducedIrreducibleComponentι_isOpenImmersion hd Z.val Z.property
    have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian j
    have : CompactSpace Y := ⟨by
      simpa using QuasiCompact.isCompact_preimage (f := j) Set.univ isOpen_univ isCompact_univ⟩
    have : IsNoetherian Y := ⟨⟩
    exact finite_finiteLevelCohomology_of_mod Y ℓ i (finite_mod_connected hℓ (j ≫ p) i) r
  exact Finite.of_injective _ (finiteLevelComponentCohomologyEquiv X hd ℓ r i).injective

end EtaleCohomology.Duality
