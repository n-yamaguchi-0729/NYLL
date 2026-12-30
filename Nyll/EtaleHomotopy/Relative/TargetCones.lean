/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.TargetLift
public import Nyll.EtaleHomotopy.Relative.GeometricStage

/-!
# Cones over a common target

Every relative hypercover lies over a canonical object in its fiber.
A cospan over isomorphisms of indices can be completed by the ordinary
fiber product of the two source hypercovers.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe v w u

namespace EtaleHomotopy.RelativeSystem

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {I : Type w} [Category.{v} I] {D : I ⥤ SpecialHypercover (x ≫ f)}

/-- The source comparison preserves the distinguished lift. -/
theorem comparison_lift (U : RelativeSystem D) :
    U.source.lift ≫ U.relative.comparisonMap.app 0 trivial = (ofIndex D U.index).source.lift := by
  apply pullback.hom_ext
  · erw [Category.assoc]
    change U.source.lift ≫ U.relative.comparisonMap.app 0 trivial ≫
        (EtaleDiagram.fiberFst (Hypercover.constMap f) (D.obj U.index).cover.toBase).app 0 trivial =
      pullback.lift x _ _ ≫ pullback.fst _ _
    unfold RelativeHypercover.comparisonMap Hypercover.intoPull
    erw [EtaleDiagram.fiberLift_fst, pullback.lift_fst]
    exact U.source.over
  · erw [Category.assoc]
    change U.source.lift ≫ U.relative.comparisonMap.app 0 trivial ≫
        (Hypercover.pullMap f (D.obj U.index).cover).app 0 trivial =
      pullback.lift x _ _ ≫ pullback.snd _ _
    erw [RelativeHypercover.comparisonMap, Hypercover.intoPull_pullMap, pullback.lift_snd]
    exact U.w

/-- The map to the canonical object in the fiber. -/
def toIndex (U : RelativeSystem D) : U ⟶ ofIndex D U.index :=
  @overIso X Y T x f I _ D U (ofIndex D U.index) (𝟙 U.index)
    (inferInstanceAs (IsIso (𝟙 U.index)))
    ⟨⟨U.relative.comparisonMap⟩, U.relative.isSpecial_comparisonMap, comparison_lift U⟩ (by
      intro n
      erw [D.map_id]
      exact (Hypercover.intoPull_pullMap (U := U.source.cover) (V := (D.obj U.index).cover)
        U.map n).trans (Category.comp_id _).symm)

variable {U V W : RelativeSystem D} (a : U ⟶ W) (b : V ⟶ W)

/-- Over an isomorphism of indices the second triangle is forced by the first. -/
theorem overIso_condition [IsIso b.index] {Z : SpecialHypercover x} (p : Z ⟶ U.source)
    (q : Z ⟶ V.source) (h : p ≫ a.source = q ≫ b.source) (n : ℕ) :
    q.map.down.app n trivial ≫ V.map.app n trivial =
      (p.map.down.app n trivial ≫ U.map.app n trivial) ≫
        (D.map (a.index ≫ inv b.index)).map.down.app n trivial := by
  have w : (D.map b.index).map.down.app n trivial ≫
      (D.map (inv b.index)).map.down.app n trivial = 𝟙 _ :=
    congrArg (fun k : D.obj V.index ⟶ D.obj V.index => k.map.down.app n trivial)
      ((D.map_comp b.index (inv b.index)).symm.trans
        ((congrArg D.map (IsIso.hom_inv_id b.index)).trans (D.map_id V.index)))
  have e : p.map.down.app n trivial ≫ a.source.map.down.app n trivial =
      q.map.down.app n trivial ≫ b.source.map.down.app n trivial :=
    congrArg (fun k : Z ⟶ W.source => k.map.down.app n trivial) h
  rw [D.map_comp]
  change _ = _ ≫ (D.map a.index).map.down.app n trivial ≫
    (D.map (inv b.index)).map.down.app n trivial
  rw [← Category.assoc, Category.assoc _ (U.map.app _ _), ← a.square.w,
    ← Category.assoc (p.map.down.app _ _), e, Category.assoc, Category.assoc,
    ← Category.assoc (b.source.map.down.app _ _), b.square.w, Category.assoc, w,
    Category.comp_id]

/-- A cone in a single fiber, allowing a change of index by isomorphism. -/
theorem cone_overIso [IsIso a.index] [IsIso b.index] :
    ∃ (R : RelativeSystem D) (p : R ⟶ U) (q : R ⟶ V), p ≫ a = q ≫ b := by
  let p := SpecialHypercover.fst a.source b.source
  let q := SpecialHypercover.snd a.source b.source
  have h := SpecialHypercover.condition a.source b.source
  let c : U.refineSource p ⟶ V :=
    @overIso X Y T x f I _ D (U.refineSource p) V (a.index ≫ inv b.index)
      (inferInstanceAs (IsIso (a.index ≫ inv b.index))) q (overIso_condition a b p q h)
  refine ⟨U.refineSource p, U.sourceMap p, c, Hom.ext ?_ h⟩
  change 𝟙 U.index ≫ a.index = (a.index ≫ inv b.index) ≫ b.index
  rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end EtaleHomotopy.RelativeSystem
