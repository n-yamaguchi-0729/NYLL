/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Copies

/-!
# Geometric points and connected components of copies

The label of a point or a connected component is intrinsic. In
particular a map from a connected scheme factors through exactly one
copy, including for infinite sets of labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Copies

variable {S X Y : Scheme.{u}} {B C : Type u}

theorem label_eq {x y : X} {b c : B} (h : ι X b x = ι X c y) : b = c :=
  congrArg Sigma.fst ((sigmaι_eq_iff (fun _ : B => X) b c x y).mp h)

/-- A map from a connected scheme lands in a single copy. -/
theorem exists_factor [ConnectedSpace S] (f : S ⟶ Copies X B) :
    ∃ (b : B) (g : S ⟶ X), g ≫ ι X b = f := by
  obtain ⟨z⟩ := (inferInstance : Nonempty S)
  obtain ⟨b, x, e⟩ := (sigmaOpenCover (fun _ : B => X)).exists_eq (f z)
  have h : Set.range f ⊆ Set.range (ι X b) :=
    (isPreconnected_range f.continuous).subset_isClopen
      (isClopen_range_sigmaι (fun _ : B => X) b) ⟨f z, ⟨z, rfl⟩, x, e⟩
  exact ⟨b, IsOpenImmersion.lift (ι X b) f h, IsOpenImmersion.lift_fac (ι X b) f h⟩

/-- Maps from a connected scheme amount to a scheme map and a label. -/
def homEquiv (S X : Scheme.{u}) (B : Type u) [ConnectedSpace S] :
    ((S ⟶ X) × B) ≃ (S ⟶ Copies X B) :=
  Equiv.ofBijective (fun p => p.1 ≫ ι X p.2) (by
    constructor
    · rintro ⟨x, b⟩ ⟨y, c⟩ e
      obtain ⟨z⟩ := (inferInstance : Nonempty S)
      have h : b = c := label_eq (x := x z) (y := y z) (congrArg (fun f => f z) e)
      subst c
      exact Prod.ext ((cancel_mono (ι X b)).mp e) rfl
    · intro f
      obtain ⟨b, g, e⟩ := exists_factor f
      exact ⟨(g, b), e⟩)

/-- Tag a geometric point. -/
def pointEquiv (P : PointFamily.{u}) (X : Scheme.{u}) (B : Type u) :
    (P.Point X × B) ≃ P.Point (Copies X B) where
  toFun p := P.map (ι X p.2) p.1
  invFun q :=
    let v := (homEquiv (P.spec q.1) X B).symm q.2
    (⟨q.1, v.1⟩, v.2)
  left_inv := by
    rintro ⟨⟨i, x⟩, b⟩
    have h := (homEquiv (P.spec i) X B).symm_apply_apply (x, b)
    exact congrArg (fun v => (Sigma.mk (β := fun i => P.spec i ⟶ X) i v.1, v.2)) h
  right_inv := by
    rintro ⟨i, x⟩
    exact congrArg (Sigma.mk (β := fun i => P.spec i ⟶ Copies X B) i)
      ((homEquiv (P.spec i) X B).apply_symm_apply x)

theorem label_eq_of_component {x y : X} {b c : B}
    (h : ConnectedComponents.mk (ι X b x) = ConnectedComponents.mk (ι X c y)) : b = c := by
  have e := (isClopen_range_sigmaι (fun _ : B => X) c).connectedComponent_subset
    (show ι X c y ∈ Set.range (ι X c) from ⟨y, rfl⟩) (ConnectedComponents.coe_eq_coe'.mp h)
  obtain ⟨z, hz⟩ := e
  exact label_eq (x := x) (y := z) hz.symm

/-- The components of copies are indexed by pairs of original components and labels. -/
def componentEquiv (X : Scheme.{u}) (B : Type u) :
    (ConnectedComponents X × B) ≃ ConnectedComponents (Copies X B) :=
  Equiv.ofBijective (fun p => schemeComponents.map (ι X p.2) p.1) (by
    constructor
    · rintro ⟨a, b⟩ ⟨a', c⟩ e
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe a'
      have h : b = c := label_eq_of_component (x := x) (y := y) e
      subst c
      refine Prod.ext ?_ rfl
      have k := congrArg (fun v => schemeComponents.map (fold X B) v) e
      change schemeComponents.map (ι X b ≫ fold X B) (ConnectedComponents.mk x) =
        schemeComponents.map (ι X b ≫ fold X B) (ConnectedComponents.mk y) at k
      rw [ι_fold] at k
      exact k
    · intro v
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe v
      obtain ⟨b, x, e⟩ := (sigmaOpenCover (fun _ : B => X)).exists_eq z
      exact ⟨(ConnectedComponents.mk x, b), congrArg ConnectedComponents.mk e⟩)

@[simp]
theorem componentEquiv_apply (x : ConnectedComponents X) (b : B) :
    componentEquiv X B (x, b) = schemeComponents.map (ι X b) x := rfl

theorem componentEquiv_map (f : X ⟶ Y) (g : B → C) (x : ConnectedComponents X) (b : B) :
    schemeComponents.map (map f g) (componentEquiv X B (x, b)) =
      componentEquiv Y C (schemeComponents.map f x, g b) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
  exact congrArg (fun i : X ⟶ Copies Y C => ConnectedComponents.mk (i x)) (ι_map f g b)

end Copies

end EtaleHomotopy
