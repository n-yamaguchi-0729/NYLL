/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Simplicial
public import Nyll.EtaleHomotopy.Pro.Homotopy.Inversion
public import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# Cohomology of the homotopy type

Apply the ordinary cochain construction to the singular simplicial set
of the realization. This gives a functor on the localized category. The
unit of the realization–singular adjunction gives the comparison to the
cohomology of the original simplicial cochains.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy

variable {A : Type s} [Category.{v} A] [Preadditive A] [HasProducts.{u} A] (M : A)

variable [CategoryWithHomology A] (n : ℕ)

/-- Singular cohomology of the geometric realization. -/
noncomputable def realizationCohomology : SSet.{u}ᵒᵖ ⥤ A :=
  SSet.toTop.op ⋙ TopCat.toSSet.op ⋙ simplicialCohomology M n

/-- Realization cohomology is invariant under weak equivalences. -/
theorem realizationCohomology_inverts :
    simplicialWeakEquivalences.{u}.op.IsInvertedBy (realizationCohomology M n) :=
  inverts_realization_of_homotopyInvariant (TopCat.toSSet.op ⋙ simplicialCohomology M n)
    fun {_ _ _ _} h ↦ simplicialCohomology_map_eq_of_homotopy M n h.toSSet

/-- The cohomology functor induced on the homotopy category by singular
cohomology of the realization. -/
noncomputable def homotopyCohomology : HoSSet.{u}ᵒᵖ ⥤ A :=
  Localization.lift (realizationCohomology M n) (realizationCohomology_inverts M n)
    simplicialHomotopyType.op

/-- The induced functor recovers realization cohomology after localization. -/
noncomputable def homotopyCohomologyIso :
    simplicialHomotopyType.{u}.op ⋙ homotopyCohomology M n ≅ realizationCohomology M n :=
  Localization.fac _ (realizationCohomology_inverts M n) _

/-- The canonical comparison induced by the unit of the realization
adjunction. -/
noncomputable def realizationCohomologyComparison :
    realizationCohomology.{u} M n ⟶ simplicialCohomology M n :=
  Functor.whiskerRight (NatTrans.op sSetTopAdj.unit) (simplicialCohomology M n)

end EtaleHomotopy
