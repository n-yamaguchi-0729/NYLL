/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.RowRepresentation
public import Nyll.EtaleHomotopy.Site.ReindexSections

/-!
# The universal section on a horizontal resolution term

The adjunction between systems and sheaves, followed by evaluation on
identity simplices, supplies sections on the whole levels of a row.
Those levels are final in its étale site, so these are precisely the
global sections of the restricted sheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Bisimplicial

open EtaleOpen

variable (X : Index ⥤ Scheme.{u}) (R : Ab.{u + 1}) (p : ℕ)

/-- Restriction to the row with first index `p`. -/
abbrev rowRestriction := reindexSheaf X (row (op ⦋p⦌)) Ab.{u + 1}

/-- Global sections of the restricted sheaf are represented by the
corresponding term of the horizontal resolution. -/
def rowSectionsEquiv (F : AbelianSheaf X) :
    ((rowResolution X R).obj (p + 1) ⟶ F) ≃
      ((constantSheaf (etaleTopology (row (op ⦋p⦌) ⋙ X)) _).obj R ⟶
        (rowRestriction X p).obj F) :=
  let Y := row (op ⦋p⦌) ⋙ X
  let G := (rowRestriction X p).obj F
  ((systemAdjunction X _).homEquiv (rowSystem R p) F).trans
    ((rowHomEquiv R p ((levelSystem X _).obj F)).trans
      ((sectionReindexEquiv (whole Y).op G.obj R).symm.trans
        ((sheafificationAdjunction (etaleTopology Y) Ab.{u + 1}).homEquiv
          ((Functor.const _).obj R) G).symm))

variable {F G : AbelianSheaf X}

/-- The identification of the universal section after taking the
underlying cone of sections on the levels. -/
theorem rowSectionsEquiv_cone (f : (rowResolution X R).obj (p + 1) ⟶ F) :
    sectionReindexEquiv (whole (row (op ⦋p⦌) ⋙ X)).op ((rowRestriction X p).obj F).obj R
      ((sheafificationAdjunction (etaleTopology (row (op ⦋p⦌) ⋙ X)) _).homEquiv _ _
        (rowSectionsEquiv X R p F f)) =
      rowEvaluation ((systemAdjunction X _).homEquiv (rowSystem R p) F f) := by
  unfold rowSectionsEquiv
  dsimp only
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

/-- The identification is natural in the coefficient sheaf. -/
theorem rowSectionsEquiv_naturality (f : (rowResolution X R).obj (p + 1) ⟶ F) (g : F ⟶ G) :
    rowSectionsEquiv X R p G (f ≫ g) =
      rowSectionsEquiv X R p F f ≫ (rowRestriction X p).map g := by
  let Y := row (op ⦋p⦌) ⋙ X
  let L := rowRestriction X p
  let adj := sheafificationAdjunction (etaleTopology Y) Ab.{u + 1}
  apply (adj.homEquiv ((Functor.const _).obj R) (L.obj G)).injective
  apply (sectionReindexEquiv (whole Y).op (L.obj G).obj R).injective
  erw [rowSectionsEquiv_cone, adj.homEquiv_naturality_right,
    (systemAdjunction X _).homEquiv_naturality_right]
  change _ = sectionReindexEquiv (whole Y).op (L.obj F).obj R
    (adj.homEquiv _ _ (rowSectionsEquiv X R p F f)) ≫
      Functor.whiskerLeft (whole Y).op (L.map g).hom
  erw [rowSectionsEquiv_cone]
  apply NatTrans.ext
  funext k
  exact (Category.assoc _ _ _).symm

/-- The universal section over row `p` of its representing object. -/
def rowGenerator :
    (constantSheaf (etaleTopology (row (op ⦋p⦌) ⋙ X)) _).obj R ⟶
      (rowRestriction X p).obj ((rowResolution X R).obj (p + 1)) :=
  rowSectionsEquiv X R p _ (𝟙 _)

theorem rowGenerator_map (f : (rowResolution X R).obj (p + 1) ⟶ F) :
    rowGenerator X R p ≫ (rowRestriction X p).map f = rowSectionsEquiv X R p F f :=
  (rowSectionsEquiv_naturality X R p (𝟙 _) f).symm.trans
    (congrArg (rowSectionsEquiv X R p F) (Category.id_comp f))

end EtaleHomotopy.Bisimplicial
