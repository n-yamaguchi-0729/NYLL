/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.ArtinMazur.Comparison
public import Nyll.EtaleHomotopy.ArtinMazur.Functor

/-!
# Detecting pro-morphisms on rigid stages

For comparison maps into the Artin–Mazur type it suffices to test on
rigid stages. The formula uses the diagonal identification of the
constant horizontal hypercover with its single row.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidIndex

variable {P : PointFamily.{u}} {X : Scheme.{u}} [IsLocallyNoetherian X]
  (c : P.Covers X) {Z : ProHoSSet.{u}}

/-- Composition with the restriction to the rigid stages just evaluates
the original map at the corresponding ordinary hypercover. -/
theorem comp_artinMazurIso_app (f : Z ⟶ artinMazurType X) (U : RigidIndex P X) :
    (f ≫ (artinMazurIso c).hom).app U = f.app (HR.obj (ordinary c U)) :=
  (artinMazurType X).comp_reindexHom_app (toHR c) f U

/-- Rigid hypercovers detect all pro-morphisms into the Artin–Mazur type. -/
theorem hom_ext {f g : Z ⟶ artinMazurType X}
    (h : ∀ U : RigidIndex P X,
      f.app (HR.obj (ordinary c U)) = g.app (HR.obj (ordinary c U))) : f = g := by
  apply (cancel_mono (artinMazurIso c).hom).mp
  apply Pro.Hom.ext
  intro U
  exact (comp_artinMazurIso_app c f U).trans
    ((h U).trans (comp_artinMazurIso_app c g U).symm)

/-- The map from the constant horizontal diagonal to the original row in the
homotopy category. -/
def diagonalHom (U : RigidIndex P X) :
    (ProSSet.toProHoSSet.obj (etaleType (base c))).diagram.obj ((constant P X).obj U) ⟶
      (HR.diagram X).obj (HR.obj (ordinary c U)) :=
  simplicialHomotopyType.map ((diagramIso c).hom.app U)

theorem constantIso_hom_app (U : RigidIndex P X) :
    (ProSSet.toProHoSSet.map (constantIso c).hom).app U =
      (ProSSet.toProHoSSet.obj (etaleType (base c))).stage
        ((constant P X).obj U) (diagonalHom c U) := by
  unfold constantIso
  erw [Pro.strictIso_hom]
  rfl

/-- Formula for the comparison isomorphism at any rigid stage. -/
theorem comparison_app (U : RigidIndex P X) :
    (etaleTypeArtinMazurIso c).hom.app (HR.obj (ordinary c U)) =
      (ProSSet.toProHoSSet.obj (etaleType (base c))).stage
        ((constant P X).obj U) (diagonalHom c U) := by
  rw [← comp_artinMazurIso_app c (etaleTypeArtinMazurIso c).hom U]
  unfold etaleTypeArtinMazurIso
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact constantIso_hom_app c U

end RigidIndex

end EtaleHomotopy
