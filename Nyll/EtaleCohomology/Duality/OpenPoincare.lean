/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.AffineCompactSupport
public import Nyll.EtaleCohomology.Duality.Poincare

/-!
# Vanishing below the dimension on smooth affine opens

A nonempty affine open in a smooth connected proper scheme is irreducible.
The ambient scheme gives the compactification for duality. The dual group
vanishes by the affine cohomological dimension bound.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor

namespace EtaleCohomology.Duality

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    {X : Scheme.{u}} [ConnectedSpace X] (p : X ⟶ Spec (.of k)) [IsProper p]
    {d : ℕ} [SmoothOfRelativeDimension d p]

include p

/-- In a smooth connected proper variety of dimension `d`, extension by
zero from a nonempty affine open has no cohomology in degrees below `d`. -/
theorem subsingleton_compactSupport_of_smooth_affineOpen (hℓ : IsUnit (ℓ : k))
    (U : X.Opens) (ha : IsAffineOpen U) (hu : (U : Set X).Nonempty)
    {i : ℕ} (hi : i < d) :
    Subsingleton (Ext.{u + 1} (unitSheaf (X := X) ℓ)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) U.ι).obj
        (unitSheaf (X := U.toScheme) ℓ)) i) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth d p
  have : CompactSpace X := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ isCompact_univ⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := ⟨⟩
  have : IrreducibleSpace X := irreducibleSpace_of_smooth_of_connectedSpace p
  have : IrreducibleSpace U.toScheme :=
    Subtype.irreducibleSpace ⟨hu,
      (IrreducibleSpace.isIrreducible_univ _).isPreirreducible.open_subset U.isOpen
        (Set.subset_univ _)⟩
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsAffine U.toScheme := ha
  have : SmoothOfRelativeDimension d (U.ι ≫ p) := by rw [← zero_add d]; infer_instance
  let jc : CompactificationOf (Over.mk (U.ι ≫ p)) :=
    { obj := StructuredArrow.mk (Y := Over.mk p) (Over.homMk U.ι rfl)
      property := ⟨inferInstanceAs (IsOpenImmersion U.ι), inferInstanceAs (IsProper p)⟩ }
  have hd : topologicalKrullDim X ≤ d :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d p).le
  obtain ⟨t, hp, _⟩ := exists_perfectTrace_of_smooth hℓ d (U.ι ≫ p) jc hd
  exact subsingleton_compactSupport_of_isDualityPerfect U.ι (U.ι ≫ p)
    ((topologicalKrullDim_le_of_etale U.ι).trans hd) (Fact.out : ℓ.Prime).pos
    (unitSheaf (X := U.toScheme) ℓ) t.toAddMonoidHom hp hi

end EtaleCohomology.Duality
