/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicFiniteness
public import Nyll.EtaleCohomology.Duality.Poincare
import Nyll.EtaleCohomology.Classical.AdicProjection
import Nyll.EtaleCohomology.Classical.ConstantModuleComparison
import Nyll.EtaleCohomology.Duality.FinitePairing
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Finite generation on a smooth proper scheme

Compactify the connected scheme by itself. The perfect pairings in opposite
degrees imply finiteness modulo ℓ. A separate adic argument treats higher
powers, the inverse limit and extension of scalars.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.ExtAdjunction Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
open EtaleCohomology.Classical

namespace EtaleCohomology.Duality

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X : Scheme.{u}} [ConnectedSpace X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p]

include hℓ p d

/-- Perfect Yoneda pairing for the constant prime field sheaf on a
smooth proper connected scheme and vanishing above the top degree. -/
theorem exists_perfectTrace_of_smooth_proper :
    let O := unitSheaf (X := X) ℓ
    ∃ t : Ext.{u + 1} O O (2 * d) →+ ZMod ℓ,
      Ext.IsDualityPerfect O O (2 * d) t O ∧
        ∀ i, 2 * d < i → Subsingleton (Ext.{u + 1} O O i) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth d p
  have : CompactSpace X := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ isCompact_univ⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := ⟨⟩
  have : IrreducibleSpace X := irreducibleSpace_of_smooth_of_connectedSpace p
  have hd : topologicalKrullDim X ≤ d :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d p).le
  obtain ⟨t, hp, hv⟩ := exists_perfectTrace_of_smooth hℓ d p (CompactificationOf.ofProper p) hd
  let O := unitSheaf (X := X) ℓ
  let J := (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) (𝟙 X)).obj O
  let e : O ≅ J := unitSheafIsoExtensionByZeroId ℓ X
  refine ⟨Ext.transportTrace t.toAddMonoidHom (Iso.refl O) e.symm,
    (Ext.isDualityPerfect_transport_iff t.toAddMonoidHom (Iso.refl O) e.symm O).mp
      (Ext.isDualityPerfect_of_iso e.symm hp), ?_⟩
  intro i hi
  have : Subsingleton (Ext.{u + 1} J J i) := hv i hi
  have : Subsingleton (Ext.{u + 1} O J i) :=
    (precomp_mk₀_bijective_of_isIso (Z := J) e.hom i).surjective.subsingleton
  exact (postcomp_mk₀_bijective_of_isIso (X := O) e.inv i).surjective.subsingleton

local instance (priority := high) (T : Scheme.{u}) :
    HasExt.{u} (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) := by
  have : IsGrothendieckAbelian.{u} (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology.{u, u + 1, u} T AddCommGrpCat.{u}
  exact IsGrothendieckAbelian.hasExt _

private theorem finite_mod (i : ℕ) : Finite (finiteLevelCohomology X ℓ 0 i) := by
  let O := unitSheaf (X := X) ℓ
  obtain ⟨t, hp, hv⟩ := exists_perfectTrace_of_smooth_proper hℓ p d
  have hf : Finite (Ext.{u + 1} O O i) := by
    rcases le_or_gt i (2 * d) with hi | hi
    · exact finite_ext_of_isDualityPerfect hp hi
    · have : Subsingleton (Ext.{u + 1} O O i) := hv i hi
      infer_instance
  have he := constantModuleExtAddEquiv (ZMod ℓ) X i
  have hN (N : ℕ) (hN : N = ℓ) :
      Finite (Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} (ZMod N)))) i) := by
    subst N
    exact Finite.of_equiv _ he.toEquiv
  exact hN (ℓ ^ (0 + 1)) (pow_one ℓ)

/-- Finite cohomology at every cyclic level for a smooth proper connected scheme. -/
theorem finite_finiteLevelCohomology_of_smooth_proper (r i : ℕ) :
    Finite (finiteLevelCohomology X ℓ r i) :=
  finite_finiteLevelCohomology_of_mod X ℓ i (finite_mod hℓ p d i) r

/-- Integral cohomology is finitely generated over the ℓ-adic integers. -/
theorem finite_ellAdicCohomology_of_smooth_proper (i : ℕ) :
    Module.Finite ℤ_[ℓ] (ellAdicCohomology X ℓ i) :=
  finite_ellAdicCohomology_of_mod X ℓ i (finite_mod hℓ p d i)

/-- Rational cohomology is finite-dimensional over the ℓ-adic numbers. -/
theorem finiteDimensional_rationalEllAdicCohomology_of_smooth_proper (i : ℕ) :
    FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ X i) :=
  finiteDimensional_rationalEllAdicCohomology_of_mod X ℓ i (finite_mod hℓ p d i)

end EtaleCohomology.Duality
