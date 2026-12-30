/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameCohomology
public import Nyll.EtaleHomotopy.Comparison.MarkedCoordinate
public import Nyll.EtaleHomotopy.Comparison.MarkedIsomorphism

/-!
# Geometric models of abelian local systems

A geometric model of a system is a sheaf with a frame and an
identification of its system with the prescribed one. A model supplies
a comparison with section cohomology at every refinement.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open EtaleFrame SimplicialHypercover Comparison

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  {U V W : SimplicialHypercover X}

/-- A sheaf realization of an abelian coefficient system at one hypercover. -/
structure AbelianSystemModel (U : SimplicialHypercover X)
    (L : LocalSystem (components.obj U.diagonal) Ab.{u}) where
  /-- The abelian sheaf. -/
  sheaf : AbelianSheaf X
  /-- The common model for the fibers. -/
  fiber : Ab.{u}
  /-- Trivialization over the vertices. -/
  frame : EtaleFrame sheaf.obj U.vertexOpen (liftAb.obj fiber)
  /-- The identification of the given system with the one obtained from the frame. -/
  iso : L ≅ frameSystem U liftAb frame

namespace AbelianSystemModel

variable {L : LocalSystem (components.obj U.diagonal) Ab.{u}}
  (M : AbelianSystemModel U L) (a b : V ⟶ U) (n : ℕ)

/-- The two pullbacks are identified through the common sheaf. -/
def refinementIso : L.pullback (components.map a.down.diagonal) ≅
    L.pullback (components.map b.down.diagonal) :=
  LocalSystem.changeAlongIso M.iso (refinedSystemIso liftAb M.frame a b)

/-- Compare the local cohomology of one stage with sections on this stage. -/
def sectionIso :
    liftAb.obj ((L.pullback (components.map a.down.diagonal)).cohomology n) ≅
      ((sectionCochains M.sheaf.obj).obj (op V)).homology n :=
  (liftedLocalCohomology _ n).mapIso
    ((LocalSystem.pullbackFunctor _ (components.map a.down.diagonal)).mapIso M.iso) ≪≫
      frameCohomologyIso M.frame a n

private theorem cancel_change {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)
    {R S T U : C} {Z : D} (i : R ≅ S) (j : T ≅ U) (f : S ⟶ U)
    {p : H.obj S ⟶ Z} {q : H.obj U ⟶ Z} (h : H.map f ≫ q = p) :
    H.map (i.hom ≫ f ≫ j.inv) ≫ H.map j.hom ≫ q = H.map i.hom ≫ p := by
  rw [← Category.assoc, ← H.map_comp, Category.assoc, Category.assoc, j.inv_hom_id,
    Category.comp_id, H.map_comp, Category.assoc, h]

theorem sectionIso_reframe :
    (liftedLocalCohomology _ n).map (M.refinementIso a b).hom ≫
      (M.sectionIso b n).hom = (M.sectionIso a n).hom := by
  let H := liftedLocalCohomology (components.obj V.diagonal) n
  let i := (LocalSystem.pullbackFunctor _ (components.map a.down.diagonal)).mapIso M.iso
  let j := (LocalSystem.pullbackFunctor _ (components.map b.down.diagonal)).mapIso M.iso
  exact cancel_change H i j (refinedSystemIso liftAb M.frame a b).hom
    (frameCohomologyIso_reframe M.frame a b n)

theorem sectionIso_refine (g : W ⟶ V) {c : W ⟶ U} (h : g ≫ a = c)
    (k : components.map g.down.diagonal ≫ components.map a.down.diagonal =
      components.map c.down.diagonal) :
    (liftedCosimplicialCohomology n).map (L.pullAlong (components.map g.down.diagonal) k) ≫
        (M.sectionIso c n).hom = (M.sectionIso a n).hom ≫
      HomologicalComplex.homologyMap ((sectionCochains M.sheaf.obj).map g.op) n := by
  let H := liftedCosimplicialCohomology.{u} n
  let D (R : SimplicialHypercover X) (p : R ⟶ U) := LocalSystem.changeMap
    ((LocalSystem.pullbackFunctor _ (components.map p.down.diagonal)).map M.iso.hom)
  change H.map _ ≫ H.map (D W c) ≫ (frameCohomologyIso M.frame c n).hom =
    (H.map (D V a) ≫ (frameCohomologyIso M.frame a n).hom) ≫ _
  erw [Category.assoc, ← Category.assoc, ← H.map_comp]
  have q := LocalSystem.pullAlong_change M.iso.hom _ k
  erw [← q, H.map_comp, Category.assoc, frameCohomologyIso_refine M.frame a n g h k]
  rfl

end AbelianSystemModel

end EtaleHomotopy
