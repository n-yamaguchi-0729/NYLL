/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.Sections
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Comparison
public import Nyll.EtaleHomotopy.Pro.Cohomology.IntegralComparison

/-!
# Cohomology of functions on the fibers of a simplicial covering

Taking ordinary cohomology on the labeled simplices computes
cohomology of the local system of functions on the fibers. The
comparison intertwines the pullbacks in both descriptions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology Limits HomologicalComplex

universe u s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{u} A] [HasProducts.{u} A]
  [Preadditive A] (L : LocalSystem X A) (M : A)

/-- Cochains of the function system compute the ordinary cochains of the covering. -/
def labelCochainsIso :
    (L.functions M).cochains ≅ (simplicialCochains M).obj (op (L.homCover M)) :=
  (alternatingCofaceMapComplex A).mapIso (L.labelIso M) ≪≫
    constantCochainsIso M (L.homCover M)

/-- Pullback in local cochains. -/
def pullCochains (f : Y ⟶ X) : L.cochains ⟶ (L.pullback f).cochains :=
  (alternatingCofaceMapComplex A).map (L.pull f)

@[reassoc]
theorem labelCochainsIso_naturality (f : Y ⟶ X) :
    (L.functions M).pullCochains f ≫ ((L.pullback f).labelCochainsIso M).hom =
      (L.labelCochainsIso M).hom ≫ (simplicialCochains M).map (L.homCoverMap M f).op := by
  unfold labelCochainsIso pullCochains
  erw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
    ← Category.assoc, ← (alternatingCofaceMapComplex A).map_comp, L.labelIso_pull,
    (alternatingCofaceMapComplex A).map_comp, Category.assoc,
    constantCochainsIso_naturality, Category.assoc]
  rfl

/-- An integral homology equivalence on the covering gives a local
cohomology equivalence with coefficients in the function system. -/
theorem quasiIso_functions (L : LocalSystem X AddCommGrpCat.{u})
    (M : AddCommGrpCat.{u}) (f : Y ⟶ X)
    (h : QuasiIso (SSet.chainComplexMap (L.homCoverMap M f) (AddCommGrpCat.of (ULift.{u} ℤ)))) :
    QuasiIso ((L.functions M).pullCochains f) := by
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (L.labelCochainsIso M)
    ((L.pullback f).labelCochainsIso M) (L.labelCochainsIso_naturality M f).symm)).mpr ?_
  exact ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr
    (isIso_simplicialCohomology_map_of_integral M n (L.homCoverMap M f) h)⟩

end EtaleHomotopy.LocalSystem
