/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.YonedaTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleRestrictionInverseImage
public import Nyll.EtaleCohomology.Classical.ExtScalars
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleFlatTensorExact

/-!
# Finite cohomological pullback in the module coordinates of duality

The comparison with the self-extension model preserves pullbacks.
For endomorphisms the comparison works with any endpoint identification,
including those supplied by the open and closed comparison squares.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.ExtUnitAction Stacks.Cohomology.GlobalSections

namespace EtaleCohomology.Classical

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)

/-- Open restriction is the inverse image in the same coordinates. -/
theorem exists_finiteLevelYonedaEquiv_restriction [IsOpenImmersion f] :
    let G := etaleModuleRestriction.{u, 0} (ZMod (ℓ ^ (r + 1))) f
    ∃ e : G.obj (unitAtLevel X ℓ r) ≅ unitAtLevel Y ℓ r,
      ∀ i (x : finiteLevelCohomology X ℓ r i),
        finiteLevelYonedaEquiv Y ℓ r i (finiteLevelCohomologyPullback ℓ f r i x) =
          selfExtCoordinates e i ((finiteLevelYonedaEquiv X ℓ r i x).mapExactFunctor G) := by
  obtain ⟨e, he⟩ := exists_finiteLevelYonedaEquiv_pullback f ℓ r
  let τ := (etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod (ℓ ^ (r + 1))) f).symm
  exact ⟨τ.app _ ≪≫ e, fun i x => (he i x).trans
    (selfExtCoordinates_map_iso τ e (finiteLevelYonedaEquiv X ℓ r i x)).symm⟩

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules

/-- The action of a scheme endomorphism supplies the transport square
with any specified map of the coefficient units. -/
theorem transportsExt_finiteLevelYonedaEquiv (g : X ⟶ X) (m : ℕ)
    (v : (etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (r + 1))) g).obj (unitAtLevel X ℓ r) ⟶
      unitAtLevel X ℓ r) (x : finiteLevelCohomology X ℓ r m) :
    TransportsExt (etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (r + 1))) g) v v
      (finiteLevelYonedaEquiv X ℓ r m x)
      (finiteLevelYonedaEquiv X ℓ r m (finiteLevelCohomologyPullback ℓ g r m x)) := by
  obtain ⟨e, he⟩ := exists_finiteLevelYonedaEquiv_pullback g ℓ r
  have h := (transportsExt_iff_selfExtCoordinates e _ _).mpr (he m x).symm
  exact h.of_unit (tensorUnitIsoConstantModuleSheaf (ZMod (ℓ ^ (r + 1))) X.smallEtaleTopology) v

variable {M : EtaleModules.{u, 0} (ZMod (ℓ ^ (r + 1))) X} (e : M ≅ unitAtLevel X ℓ r)

/-- Read the finite level as extensions of an isomorphic coefficient sheaf. -/
def finiteLevelCoordinates (m : ℕ) :
    finiteLevelCohomology X ℓ r m ≃+ Ext.{u + 1} M M m :=
  (finiteLevelYonedaEquiv X ℓ r m).trans (selfExtCoordinates e m).symm

/-- The endpoint maps supplied by any square act on these coordinates. -/
theorem transportsExt_finiteLevelCoordinates (g : X ⟶ X) (m : ℕ)
    (v : (etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (r + 1))) g).obj M ⟶ M)
    (x : finiteLevelCohomology X ℓ r m) :
    TransportsExt (etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (r + 1))) g) v v
      (finiteLevelCoordinates ℓ r e m x)
      (finiteLevelCoordinates ℓ r e m (finiteLevelCohomologyPullback ℓ g r m x)) :=
  transportsExt_coordinates_of_forall
    (fun u => transportsExt_finiteLevelYonedaEquiv ℓ r g m u x) e.symm v

end EtaleCohomology.Classical
