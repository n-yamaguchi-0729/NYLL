/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Points.Basic
public import Nyll.SchemeTheory.Morphisms.UnramifiedPointRigidity
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Rigidity at geometric points

Friedlander, *Étale Homotopy of Simplicial Schemes*, Proposition 4.1.
For a separated étale target the relative equalizer is open and closed.
One agreeing geometric point per connected component therefore suffices.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {U V X : Scheme.{u}}

/-- Maps over the base into a separated étale target agree everywhere
if they agree on a family of geometric points meeting every component. -/
theorem etale_hom_ext_of_components {P : PointFamily.{u}} {J : Type*}
    (s : J → P.Point U)
    (hs : Function.Surjective fun j => ConnectedComponents.mk (P.image (s j)))
    {p : U ⟶ X} {q : V ⟶ X} [Etale q] [IsSeparated q]
    {f g : U ⟶ V} (hf : f ≫ q = p) (hg : g ≫ q = p)
    (h : ∀ j, (s j).2 ≫ f = (s j).2 ≫ g) : f = g := by
  let A : Over X := Over.mk p
  let B : Over X := Over.mk q
  let f' : A ⟶ B := Over.homMk f hf
  let g' : A ⟶ B := Over.homMk g hg
  let e := equalizer.ι f' g'
  have : FormallyUnramified B.hom := inferInstanceAs (FormallyUnramified q)
  have : LocallyOfFiniteType B.hom := inferInstanceAs (LocallyOfFiniteType q)
  have : IsSeparated B.hom := inferInstanceAs (IsSeparated q)
  have hcl : IsClopen (Set.range e.left) :=
    ⟨e.left.isClosedEmbedding.isClosed_range, e.left.isOpenEmbedding.isOpen_range⟩
  have hmem (j : J) : P.image (s j) ∈ Set.range e.left := by
    let T : Over X := Over.mk ((s j).2 ≫ p)
    let t : T ⟶ A := Over.homMk (s j).2 rfl
    have ht : t ≫ f' = t ≫ g' := CategoryTheory.Over.OverMorphism.ext (h j)
    let b := equalizer.lift t ht
    have hb : b.left ≫ e.left = (s j).2 :=
      congrArg (fun k : T ⟶ A => k.left) (equalizer.lift_ι t ht)
    refine ⟨b.left (P.pt (s j).1), ?_⟩
    rw [← Scheme.Hom.comp_apply, hb]
    rfl
  have : Surjective e.left := by
    constructor
    intro x
    obtain ⟨j, hj⟩ := hs (ConnectedComponents.mk (x : U))
    exact hcl.connectedComponent_subset (hmem j)
      (connectedComponent_eq_iff_mem.mp (ConnectedComponents.coe_eq_coe.mp hj).symm)
  have : IsIso e.left :=
    (isIso_iff_isOpenImmersion_and_surjective e.left).mpr ⟨inferInstance, inferInstance⟩
  apply (cancel_epi e.left).mp
  exact congrArg (fun k : equalizer f' g' ⟶ B => k.left) (equalizer.condition f' g')

/-- Friedlander, Proposition 4.1. Two maps from a connected scheme over a
base into a separated étale target are determined by one geometric point.
The source need not itself be étale, and any nonempty test scheme works. -/
theorem etale_hom_ext_of_point [PreconnectedSpace U] {T : Scheme.{u}} [Nonempty T]
    {p : U ⟶ X} {q : V ⟶ X} [Etale q] [IsSeparated q]
    {f g : U ⟶ V} (hf : f ≫ q = p) (hg : g ≫ q = p)
    (t : T ⟶ U) (h : t ≫ f = t ≫ g) : f = g := by
  let A : Over X := Over.mk p
  let B : Over X := Over.mk q
  let Z : Over X := Over.mk (t ≫ p)
  let f' : A ⟶ B := Over.homMk f hf
  let g' : A ⟶ B := Over.homMk g hg
  let t' : Z ⟶ A := Over.homMk t rfl
  have : PreconnectedSpace A.left := inferInstanceAs (PreconnectedSpace U)
  have : Nonempty Z.left := inferInstanceAs (Nonempty T)
  have : FormallyUnramified B.hom := inferInstanceAs (FormallyUnramified q)
  have : LocallyOfFiniteType B.hom := inferInstanceAs (LocallyOfFiniteType q)
  have : IsSeparated B.hom := inferInstanceAs (IsSeparated q)
  exact congrArg (fun k : A ⟶ B => k.left)
    (AlgebraicGeometry.Over.hom_ext_of_nonempty_of_unramified f' g' t'
      (CategoryTheory.Over.OverMorphism.ext h))

end EtaleHomotopy
