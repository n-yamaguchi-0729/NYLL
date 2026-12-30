/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedEqualizer
public import Nyll.EtaleHomotopy.Hypercover.FiberChains
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Forgetting the marked point is initial

Friedlander, Proposition 6.3. Any two images of a geometric lift lie
in the same contractible simplicial fiber. A path joining them supplies
a point on the ordinary homotopy equalizer, giving the refinement
required for initiality.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} {P : PointFamily.{u}} {i : P.ι}
  {x : P.spec i ⟶ X _⦋0⦌}

namespace PointedHypercover

variable (U : PointedHypercover x) {V : SimplicialHypercover X}

/-- The image of the marked vertex under an unpointed map lies in the geometric fiber. -/
def imageVertex (φ : U.cover.Hom V (𝟙 X)) :
    (V.row (op ⦋0⦌)).sections x _⦋0⦌ := by
  refine ⟨U.lift ≫ φ.diagonal.app (op ⦋0⦌), ?_⟩
  have h : φ.diagonal.app (op ⦋0⦌) ≫ V.augmentation.app (op ⦋0⦌) =
      U.cover.augmentation.app (op ⦋0⦌) :=
    NatTrans.congr_app (φ.diagonal_augmentation.trans (Category.comp_id _)) _
  exact (Category.assoc _ _ _).trans ((congrArg (U.lift ≫ ·) h).trans U.over)

/-- The two images of the chosen vertex admit a path over the same geometric point. -/
theorem exists_path_pair (φ ψ : U.cover.Hom V (𝟙 X)) :
    ∃ p : P.spec i ⟶ (V.row (op ⦋0⦌)).path.obj 0 trivial,
      U.lift ≫ (SimplicialHypercover.pair φ ψ).diagonal.app (op ⦋0⦌) =
        p ≫ V.pathEndpoints.diagonal.app (op ⦋0⦌) := by
  let W := V.row (op ⦋0⦌)
  obtain ⟨H⟩ := W.sections_homotopy x (SSet.yonedaEquiv.symm (U.imageVertex φ))
    (SSet.yonedaEquiv.symm (U.imageVertex ψ))
  refine ⟨W.pathLift x (n := 0) H.h, ?_⟩
  change U.lift ≫ (Hypercover.pair W W (φ.app (op ⦋0⦌))
    (ψ.app (op ⦋0⦌))).app 0 trivial = W.pathLift x H.h ≫ W.pathEndpoints.app 0 trivial
  apply (EtaleDiagram.isPullback_fiber W.toBase W.toBase 0 trivial).hom_ext
  · erw [Category.assoc, Category.assoc, Hypercover.pair_fst, Hypercover.pathEndpoints,
      Hypercover.pair_fst]
    exact (W.pathLift_endpoint x H.h 0 (U.imageVertex φ) H.h₀).symm
  · erw [Category.assoc, Category.assoc, Hypercover.pair_snd, Hypercover.pathEndpoints,
      Hypercover.pair_snd]
    exact (W.pathLift_endpoint x H.h 1 (U.imageVertex ψ) H.h₁).symm

/-- Point the homotopy equalizer of two ordinary maps, preserving the lift in the source. -/
theorem exists_pointed_refinement (φ ψ : U.cover.Hom V (𝟙 X)) :
    ∃ (E : PointedHypercover x) (f : E ⟶ U),
      Nonempty (SimplicialHypercover.Homotopy (f.val.down.comp φ) (f.val.down.comp ψ)) := by
  obtain ⟨p, hp⟩ := U.exists_path_pair φ ψ
  let E : PointedHypercover x :=
    ⟨SimplicialHypercover.homotopyEqualizer φ ψ, pullback.lift U.lift p hp,
      (pullback.lift_fst_assoc _ _ _ _).trans U.over⟩
  exact ⟨E, ⟨⟨SimplicialHypercover.equalizerMap φ ψ⟩, pullback.lift_fst _ _ _⟩,
    ⟨SimplicialHypercover.equalizerHomotopy φ ψ⟩⟩

end PointedHypercover

namespace PointedHR

/-- Forgetting the marked geometric point is initial on homotopy categories. -/
instance initial_forget (x : P.spec i ⟶ X _⦋0⦌) : (forget x).Initial := by
  refine Functor.initial_of_exists_of_isCofiltered _ ?_ ?_
  · rintro ⟨V⟩
    let v := SSet.yonedaEquiv ((V.row (op ⦋0⦌)).sectionsPoint x)
    let U : PointedHypercover x := ⟨V, v.val, v.property⟩
    exact ⟨(quotient x).obj U, ⟨𝟙 (SimplicialHR.obj V)⟩⟩
  · rintro ⟨V⟩ ⟨U⟩ a b
    obtain ⟨φ, rfl⟩ := SimplicialHR.map_surjective U.cover V a
    obtain ⟨ψ, rfl⟩ := SimplicialHR.map_surjective U.cover V b
    obtain ⟨E, f, ⟨H⟩⟩ := U.exists_pointed_refinement φ ψ
    refine ⟨(quotient x).obj E, (quotient x).map f, ?_⟩
    change SimplicialHR.map f.val.down ≫ SimplicialHR.map φ =
      SimplicialHR.map f.val.down ≫ SimplicialHR.map ψ
    rw [← SimplicialHR.map_comp, ← SimplicialHR.map_comp]
    exact SimplicialHR.map_eq_of_homotopy (H.changeBase (Category.id_comp _))

end PointedHR

end EtaleHomotopy
