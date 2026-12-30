/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Simplex
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Characteristic maps of geometric realizations

The unit of the realization adjunction evaluates a point in a simplex.
Continuous maps defined on the standard simplices and compatible with
restriction descend along this presentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity
open scoped Simplicial SSet

universe u

namespace EtaleHomotopy.Grid

open Subdivision

variable {X Y : SSet.{u}} {Z : TopCat.{u}} {n m : ℕ}

/-- A simplex in a simplicial set parametrizes a continuous family
of points of the realization. -/
def point (x : X _⦋n⦌) : C(Simplex n, |X|) :=
  TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app X).app _ x)

theorem point_map (f : ⦋n⦌ ⟶ ⦋m⦌) (x : X _⦋m⦌) (s : Simplex n) :
    point (X.map f.op x) s = point x (StdSimplex.map f s) := by
  exact congrArg (fun a ↦ TopCat.toSSetObjEquiv |X| (op ⦋n⦌) a s)
    ((sSetTopAdj.unit.app X).naturality_apply f.op x)

theorem point_naturality (f : X ⟶ Y) (x : X _⦋n⦌) (s : Simplex n) :
    point (f.app _ x) s = SSet.toTop.map f (point x s) :=
  congrArg (fun a ↦ TopCat.toSSetObjEquiv |Y| (op ⦋n⦌) a s)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (sSetTopAdj.unit.naturality f) _) x)

/-- A family of maps defined simplex by simplex. -/
structure Family (X : SSet.{u}) (Z : TopCat.{u}) where
  /-- The map of each simplex. -/
  app : ∀ {n : ℕ}, X _⦋n⦌ → C(Simplex n, Z)
  /-- Compatibility with faces and degeneracies. -/
  natural : ∀ {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (x : X _⦋m⦌) (s : Simplex n),
    app (X.map f.op x) s = app x (StdSimplex.map f s)

namespace Family

variable (F : Family X Z)

/-- The family defines a simplicial map into the singular complex. -/
def singular : X ⟶ TopCat.toSSet.obj Z where
  app _ := TypeCat.ofHom fun x ↦ (TopCat.toSSetObjEquiv _ _).symm (F.app x)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext (F.natural f.unop x))

/-- Descent to the geometric realization. -/
def desc : |X| ⟶ Z := (sSetTopAdj.homEquiv _ _).symm F.singular

theorem desc_point (x : X _⦋n⦌) (s : Simplex n) : F.desc (point x s) = F.app x s := by
  have h : sSetTopAdj.unit.app X ≫ TopCat.toSSet.map F.desc = F.singular := by
    erw [← sSetTopAdj.homEquiv_unit]
    exact Equiv.apply_symm_apply _ _
  exact congrArg (fun a ↦ TopCat.toSSetObjEquiv Z (op ⦋n⦌) a s)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) x)

end Family

/-- Every point of a realization is represented by a simplex and coordinates. -/
theorem exists_point (p : |X|) : ∃ n, ∃ (x : X _⦋n⦌) (s : Simplex n), point x s = p := by
  let S : Set |X| := {q | ∃ n, ∃ (x : X _⦋n⦌) (s : Simplex n), point x s = q}
  let F : Family X (TopCat.of S) :=
    { app := fun x ↦ ⟨fun s ↦ ⟨point x s, _, x, s, rfl⟩, (point x).continuous.subtype_mk _⟩
      natural := fun f x s ↦ Subtype.ext (point_map f x s) }
  let j : TopCat.of S ⟶ |X| := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  have e : F.desc ≫ j = 𝟙 |X| := by
    apply (sSetTopAdj.homEquiv _ _).injective
    erw [sSetTopAdj.homEquiv_unit, sSetTopAdj.homEquiv_unit, TopCat.toSSet.map_id,
      Category.comp_id]
    refine SSet.hom_ext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun s ↦ ?_)
    exact congrArg j (F.desc_point x s)
  exact (show j (F.desc p) = p from ConcreteCategory.congr_hom e p) ▸ (F.desc p).property

end EtaleHomotopy.Grid
