/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.AbelianSystemModel

/-!
# The canonical pointed identification

For maps between pointed hypercovers, changing the map to the stage
of definition induces the unique identification fixing the base fiber.
Thus on cohomology one can pull back along an actual representative
and then use this canonical identification.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Comparison EtaleFrame SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} {P : PointFamily.{u}} {i : P.ι}
  {x : P.spec i ⟶ X _⦋0⦌} {U V W : PointedHypercover x}

namespace PointedHypercover

/-- Preservation of the marked component. -/
theorem map_vertex (a : V ⟶ U) :
    (components.map a.val.down.diagonal).app _ (V.vertex (P.pt i)) = U.vertex (P.pt i) :=
  congrArg (fun f : P.spec i ⟶ U.cover.diagonal _⦋0⦌ ↦ ConnectedComponents.mk (f (P.pt i)))
    a.property

/-- The triangle used in pullback on simplicial cohomology. -/
theorem comp_components (a : V ⟶ U) (g : W ⟶ V) :
    components.map g.val.down.diagonal ≫ components.map a.val.down.diagonal =
      components.map (g ≫ a).val.down.diagonal :=
  (components.map_comp _ _).symm

end PointedHypercover

namespace AbelianSystemModel

open PointedHypercover

variable [LocallyNoetherianLevels X]
  {L : LocalSystem (components.obj U.cover.diagonal) Ab.{u}}
  (M : AbelianSystemModel U.cover L) (a b : V ⟶ U)

theorem refinementIso_marked :
    LocalSystem.IsMarkedIso (map_vertex a) (map_vertex b) (M.refinementIso a.val b.val) := by
  apply LocalSystem.IsMarkedIso.changeAlongIso _ _ M.iso
  change (refinedSystemHom liftAb M.frame a.val b.val).hom.app
    (op ((components.obj V.cover.diagonal).elementsMk _ (V.vertex (P.pt i)))) ≫
      𝟙 M.fiber = 𝟙 M.fiber
  erw [Category.comp_id]
  exact refinedSystemHom_marked a b liftAb M.frame

variable [(components.obj X).IsPreconnected]

include M in
/-- The canonical identification is characterized intrinsically by the base fiber. -/
theorem existsUnique_markedIso :
    ∃! e : L.pullback (components.map a.val.down.diagonal) ≅
        L.pullback (components.map b.val.down.diagonal),
      LocalSystem.IsMarkedIso (map_vertex a) (map_vertex b) e := by
  have := V.preconnected
  exact ⟨M.refinementIso a.val b.val, M.refinementIso_marked a b,
    fun _ h ↦ LocalSystem.IsMarkedIso.unique _ _ h (M.refinementIso_marked a b)⟩

variable (c : W ⟶ U) (g : W ⟶ V) (n : ℕ)

/-- Pull back using a representative and identify the resulting coefficients
by any isomorphism inducing the prescribed identification on the base fiber. -/
theorem sectionIso_marked
    (d : L.pullback (components.map (g ≫ a).val.down.diagonal) ≅
      L.pullback (components.map c.val.down.diagonal))
    (hd : LocalSystem.IsMarkedIso (map_vertex (g ≫ a)) (map_vertex c) d) :
    (liftedCosimplicialCohomology n).map
        (L.pullAlong (components.map g.val.down.diagonal) (comp_components a g)) ≫
        (liftedLocalCohomology _ n).map d.hom ≫ (M.sectionIso c.val n).hom =
      (M.sectionIso a.val n).hom ≫ HomologicalComplex.homologyMap
        ((sectionCochains M.sheaf.obj).map g.val.op) n := by
  have := W.preconnected
  erw [LocalSystem.IsMarkedIso.unique _ _ hd (M.refinementIso_marked (g ≫ a) c),
    M.sectionIso_reframe (g ≫ a).val c.val n]
  exact M.sectionIso_refine a.val n g.val rfl (comp_components a g)

end AbelianSystemModel

end EtaleHomotopy
