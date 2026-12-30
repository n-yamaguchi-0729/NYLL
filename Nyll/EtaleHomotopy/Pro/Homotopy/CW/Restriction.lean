/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Parameters
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Extension
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Adjustment

/-!
# Restriction on compact-open mapping spaces

Homotopy extension gives path lifting. Its endpoint-preserving version
allows a lift up to homotopy between prescribed endpoints to be replaced
by an exact lift with those same endpoints.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.CW

/-- Path lifting and rectification of relative path classes. -/
structure LiftsPaths {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop where
  /-- Lift a path with a prescribed starting point. -/
  lift : ∀ (x : X) (y : Y) (Q : Path (f x) y),
    ∃ x' : X, ∃ P : Path x x', ∀ t, f (P t) = Q t
  /-- A lift up to relative homotopy gives an exact lift. -/
  adjust : ∀ {x x' : X} (P : Path x x') (Q : Path (f x) (f x')),
    (P.map f.continuous).Homotopic Q → ∃ P' : Path x x', P'.map f.continuous = Q

/-- The restriction map associated to a simplicial monomorphism has both
lifting properties. -/
theorem restriction {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (Z : TopCat.{u}) :
    LiftsPaths (compRightContinuousMap Z (SSet.toTop.map i).hom) where
  lift x y Q := by
    let H := transpose (Z := Z) Q.toContinuousMap
    have h (a : |A|) : H a 0 = x (SSet.toTop.map i a) :=
      congrArg (fun k : C(|A|, Z) ↦ k a) Q.source
    obtain ⟨G, hG, hG'⟩ := extend i (Z := Z) x H h
    let P : Path x (paths G 1) := ⟨paths G, ContinuousMap.ext hG, rfl⟩
    refine ⟨_, P, fun t ↦ ContinuousMap.ext fun a ↦ ?_⟩
    exact congrArg (fun p : C(I, Z) ↦ p t) (hG' a)
  adjust {x y} P Q h := by
    obtain ⟨K⟩ := h
    let H := transpose (Z := Z) K.toHomotopy.toContinuousMap
    let f := transpose (Z := Z) P.toContinuousMap
    have h (a : |A|) (t : I) : H a (0, t) = f (SSet.toTop.map i a) t :=
      congrArg (fun k : C(|A|, Z) ↦ k a) (K.toHomotopy.map_zero_left t)
    have h₀ (a : |A|) (s : I) : H a (s, 0) = H a (0, 0) :=
      congrArg (fun k : C(|A|, Z) ↦ k a) ((K.source s).trans (K.source 0).symm)
    have h₁ (a : |A|) (s : I) : H a (s, 1) = H a (0, 1) :=
      congrArg (fun k : C(|A|, Z) ↦ k a) ((K.target s).trans (K.target 0).symm)
    obtain ⟨G, hG, hG', hG''⟩ := adjust i (Z := Z) f H h h₀ h₁
    let P' : Path x y :=
      ⟨paths G, (ContinuousMap.ext hG).trans P.source, (ContinuousMap.ext hG').trans P.target⟩
    refine ⟨P', ?_⟩
    apply Path.ext
    funext t
    exact ContinuousMap.ext fun a ↦ (hG'' a t).trans
      (congrArg (fun k : C(|A|, Z) ↦ k a) (K.toHomotopy.map_one_left t))

end EtaleHomotopy.CW
