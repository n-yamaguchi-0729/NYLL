/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Cohomology
public import Nyll.EtaleHomotopy.Finiteness.PointedInitial
public import Nyll.EtaleHomotopy.Fibration.PointedCohomology

/-!
# Pointed noetherian hypercovers compute étale cohomology

Forgetting the geometric lift is initial within noetherian hypercovers.
Comparing this colimit with that over all pointed hypercovers gives an
isomorphism induced by the actual inclusion of diagrams.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedNHR

variable {X : SimplicialObject Scheme.{u}} {P : PointFamily.{u}} {i : P.ι}
  (hb : NoetherianLevels X) (x : P.spec i ⟶ X _⦋0⦌)

/-- The unpointed hypercovers underlying the pointed noetherian diagram. -/
abbrev underlying : PointedNHR x ⥤ SimplicialHR X :=
  (noetherianPointedHypercover x).ι ⋙ PointedHR.forget x

/-- The cohomology colimit does not change when the marked lift is forgotten. -/
def cohomologyForgetIso (n : ℕ) :
    SimplicialHR.cohomologyAlong (underlying x) n ≅
      SimplicialHR.cohomologyAlong (noetherianHypercover X).ι n := by
  have := initial_forget hb x
  refine NatIso.ofComponents (fun F => Functor.Final.colimitIso (forget x).op
    ((noetherianHypercover X).ι.op ⋙ SimplicialHR.sectionCohomology F.obj n)) ?_
  intro F G f
  exact (colimit.pre_map (Functor.whiskerLeft (noetherianHypercover X).ι.op
    ((SimplicialHypercover.presheafRefinementComplex X Ab.{u + 1}).cohomologyMap n f.hom))
    (forget x).op).symm

/-- On a representative, forgetting the geometric lift keeps the same class. -/
@[reassoc]
theorem ι_cohomologyForgetIso (n : ℕ) (F : AbelianSheaf X) (U : PointedNHR x) :
    SimplicialHR.cohomologyι (underlying x) F n U ≫
      (cohomologyForgetIso hb x n).hom.app F =
        SimplicialHR.cohomologyι (noetherianHypercover X).ι F n ((forget x).obj U) :=
  colimit.ι_pre ((noetherianHypercover X).ι.op ⋙ SimplicialHR.sectionCohomology F.obj n)
    (forget x).op (op U)

/-- Noetherian pointed hypercovers compute the ordinary pointed colimit. -/
def cohomologyComparison (n : ℕ) :
    SimplicialHR.cohomologyAlong (underlying x) n ≅
      SimplicialHR.cohomologyAlong (PointedHR.forget x) n :=
  cohomologyForgetIso hb x n ≪≫ SimplicialNHR.cohomologyMapIso hb n ≪≫
    (PointedHR.cohomologyMapIso x n).symm

/-- A class on a pointed noetherian hypercover maps to its own class in the
full pointed diagram. -/
@[reassoc]
theorem ι_cohomologyComparison (n : ℕ) (F : AbelianSheaf X) (U : PointedNHR x) :
    SimplicialHR.cohomologyι (underlying x) F n U ≫
      (cohomologyComparison hb x n).hom.app F =
        SimplicialHR.cohomologyι (PointedHR.forget x) F n U.obj := by
  let e := (PointedHR.cohomologyMapIso x n).app F
  let p := (cohomologyForgetIso hb x n).hom.app F
  let q := (SimplicialNHR.cohomologyMapIso hb n).hom.app F
  let a := SimplicialHR.cohomologyι (underlying x) F n U
  let b := SimplicialHR.cohomologyι (noetherianHypercover X).ι F n ((forget x).obj U)
  let c := SimplicialHR.cohomologyι (𝟭 _) F n ((forget x).obj U).obj
  let d := SimplicialHR.cohomologyι (PointedHR.forget x) F n U.obj
  have h₁ : a ≫ p = b := ι_cohomologyForgetIso hb x n F U
  have h₂ : b ≫ q = c := SimplicialNHR.ι_cohomologyMapIso hb n F ((forget x).obj U)
  have h₃ : d ≫ e.hom = c := PointedHR.ι_cohomologyMapIso x n F U.obj
  have h₄ : (d ≫ e.hom) ≫ e.inv = d := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (Category.assoc a p (q ≫ e.inv)).symm.trans
    ((congrArg (· ≫ q ≫ e.inv) h₁).trans
      ((Category.assoc b q e.inv).symm.trans
        ((congrArg (· ≫ e.inv) (h₂.trans h₃.symm)).trans h₄)))

/-- The comparison on cohomology is the canonical map induced by inclusion. -/
theorem cohomologyComparison_hom (n : ℕ) (F : AbelianSheaf X) :
    (cohomologyComparison hb x n).hom.app F =
      colimit.pre ((PointedHR.forget x).op ⋙ SimplicialHR.sectionCohomology F.obj n)
        (noetherianPointedHypercover x).ι.op := by
  apply colimit.hom_ext (F := (underlying x).op ⋙ SimplicialHR.sectionCohomology F.obj n)
  intro U
  exact (ι_cohomologyComparison hb x n F U.unop).trans
    (colimit.ι_pre ((PointedHR.forget x).op ⋙ SimplicialHR.sectionCohomology F.obj n)
      (noetherianPointedHypercover x).ι.op U).symm

/-- The comparison with étale cohomology for all abelian sheaves. -/
def cohomologyIso (n : ℕ) : SimplicialHR.cohomologyAlong (underlying x) n ≅ cohomology X n :=
  cohomologyComparison hb x n ≪≫ PointedHR.cohomologyIso x n

end EtaleHomotopy.PointedNHR
