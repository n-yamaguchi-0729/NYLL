/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.GeneratorPullback
public import Nyll.EtaleHomotopy.Site.TransportSquare

/-!
# Pullback on the first page of the étale spectral sequence

For an arbitrary map of simplicial schemes, the map of the first pages
of Friedlander's spectral sequence in bidegree `(p,q)` is ordinary
étale pullback in degree `q` along the map of schemes in degree `p`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open ExactTower.Comparison SimplexResolution

variable {X Y : SimplicialObject Scheme.{u}} (f : Y ⟶ X) (F : AbelianSheaf X)

/-- The first page comparison acts on Ext by restriction and evaluation at the
identity simplex. -/
theorem etaleFirstPage_apply (p q : ℕ)
    (x : Ext.{u + 1} ((integerResolution X).obj (p + 1)) F q) :
    (etaleFirstPage F p q).hom x =
      transport (L := restrictSheaf X (op ⦋p⦌) Ab.{u + 1})
        (levelGenerator X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) p) F q x :=
  transport_homEquiv (restrictionLeftAdjunction X (op ⦋p⦌) Ab.{u + 1})
    (termIsoExtension X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) p).inv x

/-- Compatibility of the first-page isomorphisms with ordinary étale pullback. -/
@[reassoc]
theorem etaleFirstPage_pullback (p q : ℕ) :
    (etaleFirstPage F p q).hom ≫
        (ordinaryCohomologyPullback (f.app (op ⦋p⦌)) q).app
          ((restrictSheaf X (op ⦋p⦌) Ab.{u + 1}).obj F) ≫
        (levelCohomology (Y _⦋p⦌) q).map ((inverseImageRestriction f (op ⦋p⦌)).hom.app F) =
      (((etaleSpectralPullback f).app F).hom 1).f (p, q) ≫
        (etaleFirstPage ((inverseImage f).obj F) p q).hom := by
  apply ConcreteCategory.hom_ext
  intro x
  let R := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  let n := op ⦋p⦌
  have h := transport_square (F := F) (n := q)
    (inverseImageRestriction f n).hom
    (levelGenerator X R p) ((ordinaryPullbackConstant (f.app n)).hom.app R)
    ((integerComparison f).app (p + 1)) (levelGenerator Y R p)
    (levelGenerator_pullback f R p) x
  let u := (ordinaryCohomologyPullback (f.app n) q).app
    ((restrictSheaf X n Ab.{u + 1}).obj F) ≫
      (levelCohomology (Y.obj n) q).map ((inverseImageRestriction f n).hom.app F)
  let y := transport ((integerComparison f).app (p + 1)) F q x
  exact ((congrArg u (etaleFirstPage_apply F p q x)).trans h).trans
    (etaleFirstPage_apply ((inverseImage f).obj F) p q y).symm

end EtaleHomotopy
