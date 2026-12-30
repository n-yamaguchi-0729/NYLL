/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.GeneratorPullback
public import Nyll.EtaleHomotopy.Bisimplicial.SimplicialComparison
public import Nyll.EtaleHomotopy.Bisimplicial.SpectralPullback
public import Nyll.EtaleHomotopy.Site.EtalePullback
public import Nyll.EtaleHomotopy.Site.ReindexRestriction
public import Nyll.EtaleHomotopy.Site.TransportSquare

/-!
# The geometric map on the first page of the row spectral sequence

The comparison with cohomology of each row takes the first-page map
to simplicial étale pullback along that row. The two inverse images
of the coefficient sheaf are identified by the change-of-index isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Bisimplicial

open ExactTower.Comparison

variable {X Y : Index ⥤ Scheme.{u}} (f : Y ⟶ X) (F : AbelianSheaf X)

/-- Compatibility of the universal integer section with simplicial pullback. -/
theorem integerRowGenerator_pullback (p : ℕ) :
    (pullbackIntegers (rowMap f p)).hom ≫
        (inverseImage (rowMap f p)).map (integerRowGenerator X p) ≫
          (reindexPullback f (row (op ⦋p⦌))).hom.app ((horizontalResolution X).obj (p + 1)) =
      integerRowGenerator Y p ≫ (rowRestriction Y p).map ((horizontalComparison f).app (p + 1)) :=
  let R := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  (congrArg (· ≫ (inverseImage (rowMap f p)).map (integerRowGenerator X p) ≫
    (reindexPullback f (row (op ⦋p⦌))).hom.app ((horizontalResolution X).obj (p + 1)))
      (SimplexResolution.pullbackComparison_zero (rowMap f p) R)).trans
    (rowGenerator_pullback f R p)

/-- The map in bidegree `(p,q)` is pullback on cohomology of the `p`-th row. -/
@[reassoc]
theorem firstPage_pullback (p q : ℕ) :
    (firstPage X p q).hom.app F ≫
        (EtaleHomotopy.cohomologyPullback (rowMap f p) q).app ((rowRestriction X p).obj F) ≫
        (cohomology (row (op ⦋p⦌) ⋙ Y) q).map ((reindexPullback f (row (op ⦋p⦌))).hom.app F) =
      (((spectralPullback f).app F).hom 1).f (p, q) ≫
        (firstPage Y p q).hom.app ((inverseImage f).obj F) := by
  apply ConcreteCategory.hom_ext
  exact transport_square (F := F) (n := q) (reindexPullback f (row (op ⦋p⦌))).hom
    (integerRowGenerator X p) (pullbackIntegers (rowMap f p)).hom
    ((horizontalComparison f).app (p + 1)) (integerRowGenerator Y p)
    (integerRowGenerator_pullback f p)

end EtaleHomotopy.Bisimplicial
