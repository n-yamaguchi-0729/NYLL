/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.BaseChange
public import Nyll.EtaleHomotopy.Fibration.Frame
public import Nyll.EtaleHomotopy.Hypercover.Ordinary

/-!
# Base change of frames

A frame pulls back along a map of hypercovers over a simplicial map.
Transport of the pulled back frame is identified by projecting the
edge to the original fibration and using uniqueness of the label.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PrincipalFibration

open Labels

variable {G : Type u} [Group G] {X Y : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  (P : PrincipalFibration G Y) (f : X ⟶ Y)

theorem project_rel {e : T ⟶ X _⦋1⦌} {s t : T ⟶ (P.baseChange f).Y _⦋0⦌}
    (h : (P.baseChange f).transition.Rel e s t) :
    P.transition.Rel (e ≫ f.app (op ⦋1⦌)) (s ≫ P.project f (op ⦋0⦌))
      (t ≫ P.project f (op ⦋0⦌)) := by
  obtain ⟨b, rfl, rfl, rfl⟩ := ((P.baseChange f).rel_iff _ _ _).mp h
  refine (P.rel_iff _ _ _).mpr ⟨b ≫ P.project f (op ⦋1⦌), ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (P.project_over f (op ⦋1⦌))).trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (P.baseMap_project f (SimplexCategory.δ (1 : Fin 2)).op).symm).trans
        (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans
      ((congrArg (b ≫ ·) (P.baseMap_project f (SimplexCategory.δ (0 : Fin 2)).op).symm).trans
        (Category.assoc _ _ _).symm)

theorem project_carries {e : T ⟶ X _⦋1⦌} {s t : T ⟶ (P.baseChange f).Y _⦋0⦌}
    {a : Labels T G} (h : (P.baseChange f).descent.Carries e s t a) :
    P.descent.Carries (e ≫ f.app (op ⦋1⦌)) (s ≫ P.project f (op ⦋0⦌))
      (t ≫ P.project f (op ⦋0⦌)) a := by
  have ht := P.project_rel f h
  have he : (P.baseChange f).descent.shift t a ≫ P.project f (op ⦋0⦌) =
      P.descent.shift (t ≫ P.project f (op ⦋0⦌)) a :=
    (P.level (op ⦋0⦌)).shift_down _ _ _
  erw [he] at ht
  exact ht

variable {f} {U : SimplicialHypercover X} {V : SimplicialHypercover Y}
  (C : P.descent.Frame V.augmentation) (φ : U.Hom V f)

/-- Lift the pulled back section to the fibre product. -/
def baseFrame : (P.baseChange f).descent.Frame U.augmentation where
  s := (P.projection_cartesian f (op ⦋0⦌)).lift (U.augmentation.app (op ⦋0⦌))
    (φ.diagonal.app (op ⦋0⦌) ≫ C.s) (by
      change _ = (φ.diagonal.app (op ⦋0⦌) ≫ C.s) ≫ P.descent.p
      rw [Category.assoc, C.over]
      exact congrArg (·.app (op ⦋0⦌)) φ.diagonal_augmentation.symm)
  over := (P.projection_cartesian f (op ⦋0⦌)).lift_fst _ _ _

@[reassoc]
theorem baseFrame_project :
    (P.baseFrame C φ).s ≫ P.project f (op ⦋0⦌) = φ.diagonal.app (op ⦋0⦌) ≫ C.s :=
  (P.projection_cartesian f (op ⦋0⦌)).lift_snd _ _ _

theorem baseFrame_word :
    (P.baseFrame C φ).word = pull (φ.diagonal.app (op ⦋1⦌)) C.word := by
  have a := P.project_carries f (P.baseFrame C φ).carries
  have b := C.carries.comp (φ.diagonal.app (op ⦋1⦌))
  have he (i : Fin 2) : (U.diagonal.δ i ≫ (P.baseFrame C φ).s) ≫ P.project f (op ⦋0⦌) =
      U.diagonal.δ i ≫ φ.diagonal.app (op ⦋0⦌) ≫ C.s :=
    (Category.assoc _ _ _).trans (congrArg (U.diagonal.δ i ≫ ·) (P.baseFrame_project C φ))
  erw [he 1, he 0] at a
  rw [← NatTrans.comp_app, φ.diagonal_augmentation, NatTrans.comp_app,
    ← Category.assoc, ← Category.assoc, ← SimplicialObject.δ_naturality,
    ← SimplicialObject.δ_naturality, Category.assoc, Category.assoc] at b
  exact a.unique b

theorem baseFrame_cocycle :
    (P.baseFrame C φ).cocycle = C.cocycle.pullback (components.map φ.diagonal) := by
  apply EdgeCocycle.ext
  funext z
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe z
  exact congrArg (fun a : Labels (U.diagonal _⦋1⦌) G => a z) (P.baseFrame_word C φ)

end EtaleHomotopy.PrincipalFibration
