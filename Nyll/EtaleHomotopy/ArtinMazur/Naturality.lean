/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.ArtinMazur.RigidStage

/-!
# Naturality of the rigid comparison

Compare pullback on both sides by choosing any rigid map over the
prescribed map of schemes. The result is independent of the family of
geometric points, after passing to pro-homotopy types.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidIndex

variable {P : PointFamily.{u}} {X Y : Scheme.{u}}
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (c : P.Covers X) (d : P.Covers Y)
  {f : X ⟶ Y} {U : RigidIndex P X} {V : RigidIndex P Y}

/-- A map of schemes as a map of admissible constant simplicial schemes. -/
def baseMap (f : X ⟶ Y) : base c ⟶ base d :=
  ObjectProperty.homMk ((Functor.const _).map f)

/-- Use the same rigid map at every horizontal degree. -/
def constOver (φ : U.val.Hom V.val f) :
    ((constant P X).obj U).OverHom ((constant P Y).obj V) (baseMap c d f).hom :=
  ⟨fun _ => φ⟩

/-- Naturality of the diagonal identification for maps over arbitrary schemes. -/
theorem diagonalHom_naturality (φ : U.val.Hom V.val f) :
    simplicialHomotopyType.map (HRR.stageMap (X := base c) (Y := base d) (constOver c d φ)) ≫
        diagonalHom d V =
      diagonalHom c U ≫ φ.toHom.hoMap := by
  let F := components ⋙ simplicialHomotopyType
  change F.map (HRR.diagonalMap (X := base c) (Y := base d) (constOver c d φ)) ≫
    F.map (diagonalIso d V).hom = F.map (diagonalIso c U).hom ≫ F.map φ.toHom.simplicial
  erw [← F.map_comp, ← F.map_comp]
  apply congrArg F.map
  apply NatTrans.ext
  funext s
  change φ.app s.unop.len trivial ≫ 𝟙 _ = 𝟙 _ ≫ φ.app s.unop.len trivial
  rw [Category.id_comp, Category.comp_id]

omit [IsLocallyNoetherian Y] in
/-- A rigid map over any base morphism with prescribed target. -/
theorem exists_over (f : X ⟶ Y) (V : RigidIndex P Y) :
    ∃ U : RigidIndex P X, Nonempty (U.val.Hom V.val f) := by
  obtain ⟨R, h⟩ := RigidDiagram.exists_family_over (Y := fun _ : Unit => Y)
    (fun _ => V.val) (fun _ => V.pointed) (fun _ => f)
  exact ⟨⟨R, h.pointed⟩, h.proj ()⟩

end RigidIndex

open RigidIndex

/-- The comparison in Friedlander, Proposition 4.5 respects all scheme maps. -/
@[reassoc]
theorem etaleTypeArtinMazurIso_naturality {P : PointFamily.{u}} {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (c : P.Covers X) (d : P.Covers Y)
    (f : X ⟶ Y) :
    ProSSet.toProHoSSet.map (etaleTypeMap (baseMap c d f)) ≫ (etaleTypeArtinMazurIso d).hom =
      (etaleTypeArtinMazurIso c).hom ≫ artinMazurTypeMap f := by
  apply RigidIndex.hom_ext d
  intro V
  obtain ⟨U, ⟨φ⟩⟩ := exists_over f V
  have h := etaleTypeMap_app_of_over (f := baseMap c d f) (constOver c d φ)
  have e := artinMazurTypeMap_app (U := ordinary c U) (V := ordinary d V) φ.toHom
  erw [Pro.comp_app _ (etaleTypeArtinMazurIso d).hom, Pro.comp_app _ (artinMazurTypeMap f),
    comparison_app d V, e, Pro.Hom.pull_stage, Pro.Hom.pull_stage, comparison_app c U]
  change (ProSSet.toProHoSSet.obj (etaleType (base c))).post (diagonalHom d V)
    (Pro.mapTo simplicialHomotopyType (etaleType (base c))
      ((etaleTypeMap (baseMap c d f)).app ((constant P Y).obj V))) = _
  erw [h, Pro.mapTo_stage, Pro.post_stage, diagonalHom_naturality c d φ]
  rfl

end EtaleHomotopy
