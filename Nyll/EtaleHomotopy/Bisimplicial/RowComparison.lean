/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.Acyclic
public import Nyll.EtaleHomotopy.Bisimplicial.RowSections
public import Nyll.EtaleHomotopy.Descent.DeltaIso
public import Nyll.EtaleHomotopy.Site.ReindexCohomology

/-!
# Row cohomology via the horizontal resolution

The row generator gives the comparison in every degree by transport
of Ext classes. Its degree zero is the equivalence of global sections.
Acyclicity of restricted injectives proves that the same map is
invertible in all degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Bisimplicial

open ExactTower.Comparison ModuleSheafCohomology

variable (X : Index ⥤ Scheme.{u}) (p : ℕ)

/-- The horizontal resolution of the constant integer sheaf. -/
abbrev horizontalResolution :=
  rowResolution X (AddCommGrpCat.of (ULift.{u + 1} ℤ))

/-- The comparison in the first variable of Ext for row `p`. -/
abbrev integerRowGenerator :=
  rowGenerator X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) p

/-- The actual map along the universal section is invertible in degree zero. -/
theorem rowMap_zero :
    IsIso ((transportDelta (integerRowGenerator X p)).app 0) := by
  have h (F : AbelianSheaf X) :
      IsIso (((transportDelta (integerRowGenerator X p)).app 0).app F) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    apply bijective_transport_zero.{u + 1} (integerRowGenerator X p) F
    let R := AddCommGrpCat.of (ULift.{u + 1} ℤ)
    convert (rowSectionsEquiv X R p F).bijective using 1
    exact funext (rowGenerator_map X R p)
  exact NatIso.isIso_of_isIso_app _

/-- Row cohomology as a δ-functor on the full diagram. -/
def rowDeltaIso :
    extDeltaFunctor (𝟭 (AbelianSheaf X)) ((horizontalResolution X).obj (p + 1)) ≅
      reindexDelta X (row (op ⦋p⦌)) := by
  have h : (reindexDelta X (row (op ⦋p⦌))).IsUniversal :=
    DeltaFunctor.isUniversal_of_isZero_injective _ (fun n I _ ↦ row_acyclic X I (op ⦋p⦌) n)
  have h' := extDeltaFunctor_isUniversal (𝟭 (AbelianSheaf X))
    ((horizontalResolution X).obj (p + 1)) (by
      intro I hI n x
      exact Ext.eq_zero_of_injective (I := I) x)
  have := rowMap_zero X p
  exact Resolution.deltaIsoOfMap (transportDelta (integerRowGenerator X p))

/-- All degrees of the row comparison, natural in the coefficients. -/
def rowCohomologyIso (q : ℕ) :
    extFunctorObj.{u + 1} ((horizontalResolution X).obj (p + 1)) q ≅
      rowRestriction X p ⋙ cohomology (row (op ⦋p⦌) ⋙ X) q :=
  Resolution.deltaIsoApp (rowDeltaIso X p) q

theorem rowCohomologyIso_hom (q : ℕ) (F : AbelianSheaf X) :
    (rowCohomologyIso X p q).hom.app F =
      AddCommGrpCat.ofHom (transport (integerRowGenerator X p) F q) := rfl

end EtaleHomotopy.Bisimplicial
