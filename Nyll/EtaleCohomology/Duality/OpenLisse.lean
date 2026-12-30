/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.TopOpen
public import Nyll.EtaleCohomology.Duality.Poincare
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityCoreStrongInduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.GoodTraceExistence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyPointClassProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.LocalPurity
import Nyll.EtaleCohomology.Duality.SupportedAdjunction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseDualityOfUnit
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.SeparatedCohomologicalDimensionBoundProof

/-!
# Prime field duality on the ambient scheme for a sheaf on an open

The compactification is the original smooth proper variety. Changing
the dualizing sheaf to its restriction extended by zero allows the
ambient trace to be used for sections supported on the open.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.ExtAdjunction Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor

namespace EtaleCohomology.Duality

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k))

include hℓ in
/-- The induction on the dimension supplies the unit input for
duality with arbitrary finite locally constant prime-field coefficients. -/
theorem unitPoincareUpTo (d : ℕ) : UnitPoincareDualityUpTo ℓ k d := by
  intro e _ W p _ _ _ jc hdim t ht
  have hg := isGoodTraceAux_of_injective hℓ (topCohomologyPointClass ℓ k hℓ)
    e e W p jc t ht
  exact isDualityPerfect_unitSheaf_of_isGoodTrace ℓ (Purity.localPurity k ℓ hℓ)
    (poincareDualityCore hℓ) e p jc hdim t hg

variable {X : Scheme.{u}} [IrreducibleSpace X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (m : ℕ) [SmoothOfRelativeDimension (m + 1) p] (U : X.Opens)
    (hu : (U : Set X).Nonempty)

include p

/-- The upper bound for Ext from a locally constant sheaf extended
by zero, against the ambient constant sheaf. -/
theorem subsingleton_lisse_open
    (F : EtaleModules.{u, 0} (ZMod ℓ) U)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ)
      U.toScheme.smallEtaleTopology F)
    (q : ℕ) (hq : 2 * (m + 1) < q) :
    Subsingleton (Ext.{u + 1}
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) U.ι).obj F) (unitSheaf (X := X) ℓ) q) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  let O := unitSheaf (X := X) ℓ
  let a := etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ) U.ι
  have hd := (topologicalKrullDim_le_of_etale U.ι).trans
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (m + 1) p).le
  have := cohomologicalDimensionInput_of_isAlgClosed ℓ k U.toScheme (U.ι ≫ p) (m + 1) hd F
    ((etaleModuleRestriction.{u, 0} (ZMod ℓ) U.ι).obj O) hF q hq
  exact (extMap_bijective a F O q).surjective.subsingleton

include hℓ hu in
/-- The trace on the original variety induces perfect duality for
extensions by zero of locally constant finite prime-field modules. -/
theorem isDualityPerfect_lisse_open
    (t : Ext.{u + 1} (unitSheaf (X := X) ℓ) (unitSheaf (X := X) ℓ) (2 * (m + 1)) →+ ZMod ℓ)
    (ht : Function.Injective t) (F : EtaleModules.{u, 0} (ZMod ℓ) U)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ)
      U.toScheme.smallEtaleTopology F) :
    Ext.IsDualityPerfect (unitSheaf (X := X) ℓ) (unitSheaf (X := X) ℓ) (2 * (m + 1)) t
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) U.ι).obj F) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IrreducibleSpace U.toScheme :=
    Subtype.irreducibleSpace ⟨hu,
      (IrreducibleSpace.isIrreducible_univ _).isPreirreducible.open_subset U.isOpen
        (Set.subset_univ _)⟩
  have : SmoothOfRelativeDimension (m + 1) (U.ι ≫ p) := by rw [← zero_add (m + 1)]; infer_instance
  let jc : CompactificationOf (Over.mk (U.ι ≫ p)) :=
    { obj := StructuredArrow.mk (Y := Over.mk p) (Over.homMk U.ι rfl)
      property := ⟨inferInstanceAs (IsOpenImmersion U.ι), inferInstanceAs (IsProper p)⟩ }
  let O := unitSheaf (X := X) ℓ
  let E := etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) U.ι
  let a := etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ) U.ι
  let c : unitSheaf (X := U.toScheme) ℓ ≅
      (etaleModuleRestriction.{u, 0} (ZMod ℓ) U.ι).obj O :=
    ((etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) U.ι).app
      (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))).symm ≪≫
      (etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod ℓ) U.ι).app O
  let t₁ := Ext.pullbackTrace t (a.counit.app O)
  let t₂ := Ext.pullbackTrace t₁ (E.map c.hom)
  have ht₁ : Function.Injective t₁ := ht.comp (injective_top_counit ℓ p m U hu)
  have ht₂ : Function.Injective t₂ :=
    ht₁.comp (postcomp_mk₀_bijective_of_isIso (X := O) (E.map c.hom) _).injective
  apply (Ext.isDualityPerfect_pullbackTrace_iff t (a.counit.app O) (E.obj F)
    (bijective_postcomp_counit a F O)).mp
  apply (Ext.isDualityPerfect_pullbackTrace_iff t₁ (E.map c.hom) (E.obj F)
    (fun q => postcomp_mk₀_bijective_of_isIso (X := E.obj F) (E.map c.hom) q)).mp
  exact lisseDualityOfUnitInput ℓ k hℓ (m + 1) (unitPoincareUpTo hℓ (m + 1)) U.toScheme
    (U.ι ≫ p) jc (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (m + 1) p).le
    t₂ ht₂ F hF

end EtaleCohomology.Duality
