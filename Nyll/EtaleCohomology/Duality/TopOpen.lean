/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.CompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ProperLocallyConstantDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityFibrationStepProof
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Injectivity of the extension map in top degree

The complement of a nonempty open in a smooth irreducible variety has
strictly smaller dimension. Its ordinary cohomology in the penultimate
degree vanishes. Consequently a trace on the ambient variety induces
an injective trace on cohomology with compact support in the open.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.ExtAdjunction Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor

namespace EtaleCohomology.Duality

variable {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime]
    {X Z : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] (m : ℕ)

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

include p in
private theorem vanishing_directImage (i : Z ⟶ X) [IsClosedImmersion i]
    (hd : topologicalKrullDim Z ≤ m) (M : EtaleModules.{u, 0} (ZMod ℓ) Z)
    (q : ℕ) (hq : 2 * m < q) :
    Subsingleton (Ext.{u + 1} (unitSheaf (X := X) ℓ)
      ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) i).obj M) q) := by
  have : PreservesFiniteLimits (etaleModuleDirectImage.{u, 0} (ZMod ℓ) i) := by
    have := (etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) i).rightAdjoint_preservesLimits.{0, 0}
    infer_instance
  have := subsingleton_ext_unitSheaf_of_proper (i ≫ p) m hd M q hq
  let a := etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) i
  let c := (etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) i).app
    (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))
  exact ((precomp_mk₀_bijective_of_isIso (Z := M) c.inv q).injective.comp
    (extMap_bijective a (unitSheaf (X := X) ℓ) M q).injective).subsingleton

private theorem dim_complement [IrreducibleSpace X] [IsNoetherian X]
    (hX : topologicalKrullDim X ≤ (m + 1 : ℕ))
    (U : X.Opens) (hu : (U : Set X).Nonempty) (i : Z ⟶ X) [IsClosedImmersion i]
    (hi : Set.range i.base = (U : Set X)ᶜ) : topologicalKrullDim Z ≤ m := by
  have hint : interior ((U : Set X)ᶜ) = ∅ := by
    rw [interior_compl, (U.isOpen.dense hu).closure_eq, Set.compl_univ]
  have hlt := topologicalKrullDim_lt_of_isClosed_of_interior_eq_empty U.isOpen.isClosed_compl
    hint hX i.isEmbedding.isInducing hi.le
  rcases hz : topologicalKrullDim Z with _ | y
  · exact bot_le
  rw [hz] at hlt
  have hy : y < (m : ℕ∞) + 1 := by exact_mod_cast WithBot.coe_lt_coe.1 hlt
  exact WithBot.coe_le_coe.2 (Order.le_of_lt_add_one hy)

include p in
/-- The top-degree counit is injective for the unit sheaf on any
nonempty open of a smooth irreducible proper variety. -/
theorem injective_top_counit [IrreducibleSpace X] [SmoothOfRelativeDimension (m + 1) p]
    (U : X.Opens) (hu : (U : Set X).Nonempty) :
    let O := unitSheaf (X := X) ℓ
    let a := etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ) U.ι
    Function.Injective (fun z : Ext.{u + 1} O
      ((etaleModuleExtensionByZeroOfRestriction.{u, 0} (ZMod ℓ) U.ι).obj O) (2 * (m + 1)) =>
        z.comp (Ext.mk₀ (a.counit.app O)) (add_zero _)) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := ⟨⟩
  obtain ⟨T, i, hi, hT⟩ := exists_isClosedImmersion_range_eq ((U : Set X)ᶜ)
    U.isOpen.isClosed_compl
  have hd := dim_complement m
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (m + 1) p).le U hu i hT
  have he : Set.range U.ι.base = (Set.range i.base)ᶜ := by
    rw [hT, compl_compl, Scheme.Opens.range_ι]
  let O := unitSheaf (X := X) ℓ
  obtain ⟨_, hs⟩ := shortExact_etaleModuleExtensionByZero_directImage (ZMod ℓ) i U.ι he O
  have hv := vanishing_directImage ℓ p m i hd
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) i).obj O) (2 * m + 1) (by omega)
  dsimp only
  intro x y hxy
  let ε := (etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ) U.ι).counit.app O
  have hz : (x - y).comp (Ext.mk₀ ε)
      (add_zero _) = 0 := by
    rw [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, ← sub_eq_add_neg, sub_eq_zero]
    exact hxy
  obtain ⟨z, hz'⟩ := Ext.covariant_sequence_exact₁ O hs (x - y) hz
    (show 2 * m + 1 + 1 = 2 * (m + 1) by omega)
  apply sub_eq_zero.mp
  rw [← hz', hv.elim z 0, Ext.zero_comp]

end EtaleCohomology.Duality
