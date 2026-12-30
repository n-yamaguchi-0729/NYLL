/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteLevelCup
public import Nyll.EtaleCohomology.Classical.UnitExtLift

/-!
# Comparing finite-level cohomology with the duality category

The additive comparison is obtained by undoing the transport used to
define NYLL's product before applying the change of coefficient universe.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections

namespace EtaleCohomology.Classical

variable (X : Scheme.{u}) (ℓ r : ℕ)

/-- The rank-one sheaf with coefficients at level `r` in the larger universe. -/
abbrev unitAtLevel :=
  (constantModuleSheaf (ZMod (ℓ ^ (r + 1))) X.smallEtaleTopology :
    EtaleModules.{u, 0} (ZMod (ℓ ^ (r + 1))) X)

/-- Transport the original module cohomology into the duality universe. -/
def unitCohomologyYonedaEquiv (Λ : Type) [CommRing Λ] (i : ℕ) :
    etaleCohomology X (ULift.{u} Λ) (liftedUnitSheaf X Λ) i ≃+
      Ext.{u + 1} (constantModuleSheaf Λ X.smallEtaleTopology : EtaleModules.{u, 0} Λ X)
        (constantModuleSheaf Λ X.smallEtaleTopology) i :=
  (etaleConstantModuleExtCohomologyEquiv X (ULift.{u} Λ)
    (liftedUnitSheaf X Λ) i).symm.toAddEquiv.trans (unitExtLift X Λ i)

/-- The comparison from ordinary cohomology to the self-extensions of
the coefficient sheaf appearing in Poincaré duality. -/
def finiteLevelYonedaEquiv (i : ℕ) :
    finiteLevelCohomology X ℓ r i ≃+
      Ext.{u + 1} (unitAtLevel X ℓ r) (unitAtLevel X ℓ r) i :=
  (finiteLevelConstantModuleEquiv X ℓ r i).symm.trans
    (unitCohomologyYonedaEquiv X (ZMod (ℓ ^ (r + 1))) i)

end EtaleCohomology.Classical
