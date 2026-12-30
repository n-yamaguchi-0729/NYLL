/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.MapDiagonal
public import Nyll.EtaleHomotopy.Whitehead.Naturality

/-!
# Diagonal maps between the concrete models

Choose a refinement whose transition maps factor through one diagonal
after applying a functor which factors through the localization.
In particular, this applies to homotopy groups in any positive degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u v z

namespace EtaleHomotopy.Whitehead.Stage

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  {D : Type z} [Category.{v} D] {H : HoPointedSSet.{u} ⥤ D} {G : PointedSSet.{u} ⥤ D}
  (e : pointedHomotopyType ⋙ H ≅ G) (r : Stage f)

/-- Compare the image of a source stage and that of its model. -/
def sourceImage : H.obj (P.diagram.obj r.i).obj ≅ G.obj r.X :=
  H.mapIso r.sourceIso ≪≫ e.app r.X

/-- Compare the image of a target stage and that of its graph model. -/
def targetImage : H.obj (Q.diagram.obj r.j).obj ≅ G.obj r.B :=
  H.mapIso r.targetIso ≪≫ e.app r.B

@[reassoc]
theorem inclusion_image : H.map r.a.hom ≫ (r.targetImage e).hom =
    (r.sourceImage e).hom ≫ G.map r.inc := by
  dsimp only [targetImage, sourceImage, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← H.map_comp, r.inclusion_square, H.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (fun g ↦ H.map r.sourceIso.hom ≫ g) (e.hom.naturality r.inc)

variable {r} {s : Stage f} (d : Refinement s r)

@[reassoc]
theorem Refinement.source_image : H.map (P.diagram.map d.left).hom ≫
    (r.sourceImage e).hom = (s.sourceImage e).hom ≫ G.map d.src := by
  dsimp only [sourceImage, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← H.map_comp, d.source_naturality, H.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (fun g ↦ H.map s.sourceIso.hom ≫ g) (e.hom.naturality d.src)

@[reassoc]
theorem Refinement.target_image : H.map (Q.diagram.map d.right).hom ≫
    (r.targetImage e).hom = (s.targetImage e).hom ≫ G.map d.tgt := by
  dsimp only [targetImage, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← H.map_comp, d.target_naturality, H.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (fun g ↦ H.map s.targetIso.hom ≫ g) (e.hom.naturality d.tgt)

variable (r)

include e in
theorem exists_model_diagonal
    (h : IsIso ((Pro.map H).map ((Pro.map connectedInclusion).map f))) :
    ∃ (s : Stage f) (d : Refinement s r) (m : G.obj s.B ⟶ G.obj r.X),
      G.map s.inc ≫ m = G.map d.src ∧ m ≫ G.map r.inc = G.map d.tgt := by
  have : IsIso ((Pro.map (connectedInclusion ⋙ H)).map f) := by
    rw [Pro.map_comp]
    exact h
  obtain ⟨s, d, m, hl, hr⟩ := r.exists_diagonal (connectedInclusion ⋙ H)
  change H.map s.a.hom ≫ m = H.map (P.diagram.map d.left).hom at hl
  change m ≫ H.map r.a.hom = H.map (Q.diagram.map d.right).hom at hr
  refine ⟨s, d, (s.targetImage e).inv ≫ m ≫ (r.sourceImage e).hom, ?_, ?_⟩
  · apply (cancel_epi (s.sourceImage e).hom).mp
    erw [← Category.assoc, ← s.inclusion_image, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, hl, d.source_image]
  · apply (cancel_epi (s.targetImage e).hom).mp
    erw [Category.assoc (s.targetImage e).inv, Iso.hom_inv_id_assoc, Category.assoc m,
      ← r.inclusion_image,
      ← Category.assoc, hr, d.target_image]

end EtaleHomotopy.Whitehead.Stage
