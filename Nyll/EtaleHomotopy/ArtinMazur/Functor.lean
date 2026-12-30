/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.ArtinMazur.Stage

/-!
# Functoriality of the Artin–Mazur type

The definition uses geometric pullback. The stage formula allows any map
of hypercovers over the given morphism of schemes, so functoriality does
not require strict functoriality of fiber products.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y Z : Scheme.{u}} {U : Hypercover X} {V : Hypercover Y} {f : X ⟶ Y}

/-- The pro-morphism induced by a morphism of schemes. -/
def artinMazurTypeMap (f : X ⟶ Y) : artinMazurType X ⟶ artinMazurType Y where
  app V := Hypercover.stage (Hypercover.pullMap f V.as)
  naturality := by
    rintro ⟨V⟩ ⟨W⟩ i
    obtain ⟨φ, rfl⟩ := HR.map_surjective V W i
    let ψ := Hypercover.pullMap f V
    change (artinMazurType X).post φ.hoMap
      ((artinMazurType X).stage (HR.obj (Hypercover.pull f V)) ψ.hoMap) =
      Hypercover.stage (Hypercover.pullMap f W)
    erw [Pro.post_stage, ← EtaleDiagram.Hom.hoMap_comp]
    exact Hypercover.stage_eq ((ψ.comp φ).changeBase (Category.comp_id _))
      (Hypercover.pullMap f W)

/-- Formula at an arbitrary representative, independent of the choice of pullback. -/
theorem artinMazurTypeMap_app (φ : U.Hom V f) :
    (artinMazurTypeMap f).app (HR.obj V) = (artinMazurType X).stage (HR.obj U) φ.hoMap :=
  Hypercover.stage_eq (Hypercover.pullMap f V) φ

@[simp]
theorem artinMazurTypeMap_id (X : Scheme.{u}) : artinMazurTypeMap (𝟙 X) = 𝟙 (artinMazurType X) := by
  apply Pro.Hom.ext
  rintro ⟨U⟩
  refine (artinMazurTypeMap_app (U := U) (V := U) U.toEtaleDiagram.id).trans ?_
  exact congrArg ((artinMazurType X).stage (HR.obj U))
    ((components ⋙ simplicialHomotopyType).map_id U.simplicial)

theorem artinMazurTypeMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    artinMazurTypeMap (f ≫ g) = artinMazurTypeMap f ≫ artinMazurTypeMap g := by
  apply Pro.Hom.ext
  rintro ⟨T⟩
  let φ := Hypercover.pullMap f (Hypercover.pull g T)
  let ψ := Hypercover.pullMap g T
  refine (artinMazurTypeMap_app (φ.comp ψ)).trans ?_
  exact congrArg ((artinMazurType X).stage _) (EtaleDiagram.Hom.hoMap_comp φ ψ)

/-- The Artin–Mazur étale homotopy type, functorial on schemes. -/
def artinMazur : Scheme.{u} ⥤ ProHoSSet.{u} where
  obj := artinMazurType
  map := artinMazurTypeMap
  map_id := artinMazurTypeMap_id
  map_comp := artinMazurTypeMap_comp

end EtaleHomotopy
