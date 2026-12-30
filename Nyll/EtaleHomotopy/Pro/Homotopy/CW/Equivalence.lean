/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Precomposition
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Homotopy equivalences and relative path classes

A homotopy equivalence induces a bijection of relative homotopy classes
of paths between any pair of points. This also holds for the induced
maps on compact-open mapping spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap

namespace EtaleHomotopy.CW

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A given continuous map underlies a homotopy equivalence. -/
def EquivMap (f : C(X, Y)) : Prop := ∃ e : X ≃ₕ Y, e.toFun = f

namespace EquivMap

variable {f : C(X, Y)} {g : C(Y, Z)}

theorem id : EquivMap (ContinuousMap.id X) := ⟨HomotopyEquiv.refl X, rfl⟩

theorem comp (hg : EquivMap g) (hf : EquivMap f) : EquivMap (g.comp f) := by
  obtain ⟨e, rfl⟩ := hf
  obtain ⟨e', rfl⟩ := hg
  exact ⟨e.trans e', rfl⟩

theorem homotopic {f' : C(X, Y)} (hf : EquivMap f) (h : f.Homotopic f') : EquivMap f' := by
  obtain ⟨e, rfl⟩ := hf
  exact ⟨⟨f', e.invFun, ((Homotopic.refl _).comp h.symm).trans e.left_inv,
    (h.symm.comp (Homotopic.refl _)).trans e.right_inv⟩, rfl⟩

theorem precomp (hf : EquivMap f) (Z : Type*) [TopologicalSpace Z] :
    EquivMap (compRightContinuousMap Z f) := by
  obtain ⟨e, rfl⟩ := hf
  exact ⟨precompEquiv Z e, rfl⟩

/-- A homotopy equivalence induces a bijection on relative path classes. -/
theorem paths_bijective (hf : EquivMap f) (x y : X) :
    Function.Bijective (fun P : Path.Homotopic.Quotient x y ↦ P.map f) := by
  obtain ⟨e, rfl⟩ := hf
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  exact E.fullyFaithfulFunctor.map_bijective (FundamentalGroupoid.mk x)
    (FundamentalGroupoid.mk y)

/-- Descend a path through a homotopy equivalence up to homotopy relative
to its endpoints. -/
theorem lift_path (hf : EquivMap f) (x y : X) (P : Path (f x) (f y)) :
    ∃ Q : Path x y, (Q.map f.continuous).Homotopic P := by
  obtain ⟨⟨Q⟩, hQ⟩ := (hf.paths_bijective x y).2 (Path.Homotopic.Quotient.mk P)
  exact ⟨Q, Path.Homotopic.Quotient.exact hQ⟩

theorem reflect_paths (hf : EquivMap f) {x y : X} {P Q : Path x y}
    (h : (P.map f.continuous).Homotopic (Q.map f.continuous)) : P.Homotopic Q :=
  Path.Homotopic.Quotient.exact ((hf.paths_bijective x y).1 (Path.Homotopic.Quotient.eq.mpr h))

/-- Every target point can be joined by a path to a point in the image. -/
theorem exists_path (hf : EquivMap f) (y : Y) :
    ∃ x : X, Nonempty (Path y (f x)) := by
  obtain ⟨e, rfl⟩ := hf
  exact ⟨e.invFun y, ⟨e.right_inv.symm.some.evalAt y⟩⟩

end EquivMap

end EtaleHomotopy.CW
