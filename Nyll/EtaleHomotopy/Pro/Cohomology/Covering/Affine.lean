/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Disk

/-!
# Affine restrictions upstairs in a covering

View a lifted simplex as a map from the singular parameter simplex
and evaluate on the affine subsimplex. Uniqueness of disk lifts gives
strict associativity. This supplies barycentric subdivision operators
and their chain homotopies on arbitrary simplicial coverings.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.CartesianCover

open Subdivision

variable {A : SSet.{u}} {X : TopCat.{u}} {p : A ⟶ TopCat.toSSet.obj X}
  (hp : CartesianCover p) {l m n : ℕ}

/-- The canonical extension of a lifted simplex to its singular parameter space. -/
def diskLift (x : A _⦋n⦌) : singularDisk n ⟶ A :=
  (hp.exists_disk_lift x).choose

/-- The extension lies over the parameterization of the projected simplex. -/
theorem diskLift_over (x : A _⦋n⦌) :
    hp.diskLift x ≫ p = evaluate (p.app _ x) :=
  (hp.exists_disk_lift x).choose_spec.1

/-- The universal parameter simplex is carried to the lifted simplex. -/
theorem diskLift_universal (x : A _⦋n⦌) :
    (hp.diskLift x).app _ (universal n) = x :=
  (hp.exists_disk_lift x).choose_spec.2

/-- Evaluate a lifted simplex on an affine map. -/
def act (x : A _⦋n⦌) (f : Affine m n) : A _⦋m⦌ :=
  (hp.diskLift x).app _ (restrict (universal n) f)

/-- The projection takes affine restrictions to ordinary affine restrictions. -/
theorem act_over (x : A _⦋n⦌) (f : Affine m n) :
    p.app _ (hp.act x f) = restrict (p.app _ x) f :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (hp.diskLift_over x) _) (restrict (universal n) f)

/-- Extending after restriction gives the same lift as precomposition. -/
theorem diskLift_act (x : A _⦋n⦌) (f : Affine m n) :
    hp.diskLift (hp.act x f) = evaluate (restrict (universal n) f) ≫ hp.diskLift x := by
  apply hp.disk_ext
  · rw [diskLift_over, act_over, Category.assoc, diskLift_over]
    rfl
  · exact hp.diskLift_universal _

/-- Affine restriction respects composition in the covering. -/
theorem act_comp (x : A _⦋n⦌) (f : Affine m n) (g : Affine l m) :
    hp.act x (f.comp g) = hp.act (hp.act x f) g :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (hp.diskLift_act x f) _)
    (restrict (universal m) g)).symm

/-- Restriction to an affine face upstairs is the simplicial face map. -/
theorem act_face (x : A _⦋n + 1⦌) (i : Fin (n + 2)) :
    hp.act x (face i) = A.δ i x := by
  change (hp.diskLift x).app _ ((singularDisk (n + 1)).δ i (universal (n + 1))) = _
  rw [SSet.δ_naturality_apply, diskLift_universal]

/-- Affine structure for subdivision on the covering. -/
def affine : AffineRestriction A where
  act := hp.act
  act_id := hp.diskLift_universal
  act_comp := hp.act_comp
  act_face := hp.act_face

end EtaleHomotopy.CartesianCover
