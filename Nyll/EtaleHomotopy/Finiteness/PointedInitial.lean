/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.RowInitial
public import Nyll.EtaleHomotopy.Fibration.PointedInitial

/-!
# Pointed initiality for noetherian hypercovers

Over a geometric point every noetherian hypercover admits a marked
vertex. Two unpointed maps become homotopic on the homotopy equalizer
pointed by a path between their images of the vertex. This equalizer
is still noetherian.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedNHR

variable {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}} {P : PointFamily.{u}} {i : P.ι}

/-- Forgetting the point between the noetherian full subcategories. -/
def forget (x : T ⟶ X _⦋0⦌) : PointedNHR x ⥤ SimplicialNHR X :=
  (noetherianHypercover X).lift
    ((noetherianPointedHypercover x).ι ⋙ PointedHR.forget x) (fun U => U.property)

variable (hb : NoetherianLevels X) (x : P.spec i ⟶ X _⦋0⦌)

include hb

/-- Initiality after forgetting a marked geometric lift while retaining
noetherianity. -/
theorem initial_forget : (forget x).Initial := by
  have := isCofiltered hb x
  refine Functor.initial_of_exists_of_isCofiltered _ ?_ ?_
  · intro V
    let v := SSet.yonedaEquiv ((V.obj.as.row (op ⦋0⦌)).sectionsPoint x)
    let U : PointedHypercover x := ⟨V.obj.as, v.val, v.property⟩
    exact ⟨⟨(PointedHR.quotient x).obj U, V.property⟩,
      ⟨ObjectProperty.homMk (𝟙 V.obj)⟩⟩
  · intro V U a b
    obtain ⟨φ, hφ⟩ := SimplicialHR.map_surjective U.obj.as.cover V.obj.as a.hom
    obtain ⟨ψ, hψ⟩ := SimplicialHR.map_surjective U.obj.as.cover V.obj.as b.hom
    obtain ⟨p, hp⟩ := U.obj.as.exists_path_pair φ ψ
    let E : PointedHypercover x :=
      ⟨SimplicialHypercover.homotopyEqualizer φ ψ, pullback.lift U.obj.as.lift p hp,
        (pullback.lift_fst_assoc _ _ _ _).trans U.obj.as.over⟩
    let f : E ⟶ U.obj.as :=
      ⟨⟨SimplicialHypercover.equalizerMap φ ψ⟩, pullback.lift_fst _ _ _⟩
    let W : PointedNHR x := ⟨(PointedHR.quotient x).obj E,
      SimplicialHypercover.Noetherian.homotopyEqualizer hb U.property V.property φ ψ⟩
    refine ⟨W, ObjectProperty.homMk ((PointedHR.quotient x).map f), ?_⟩
    apply (noetherianHypercover X).ι.map_injective
    change SimplicialHR.map (SimplicialHypercover.equalizerMap φ ψ) ≫ a.hom =
      SimplicialHR.map (SimplicialHypercover.equalizerMap φ ψ) ≫ b.hom
    rw [← hφ, ← hψ, ← SimplicialHR.map_comp, ← SimplicialHR.map_comp]
    exact SimplicialHR.map_eq_of_homotopy
      ((SimplicialHypercover.equalizerHomotopy φ ψ).changeBase (Category.id_comp _))

/-- Every row evaluation remains initial on pointed noetherian hypercovers. -/
theorem initial_evaluateHR (s : SimplexCategoryᵒᵖ) :
    ((noetherianPointedHypercover x).ι ⋙ PointedHR.forget x ⋙
      SimplicialHR.evaluate X s).Initial := by
  have := initial_forget hb x
  have := SimplicialNHR.initial_evaluateHR hb s
  exact inferInstanceAs
    (forget x ⋙ (noetherianHypercover X).ι ⋙ SimplicialHR.evaluate X s).Initial

end EtaleHomotopy.PointedNHR
