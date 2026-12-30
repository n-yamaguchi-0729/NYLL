/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Descent
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Gluing multiplicative transport

We record the two gluing properties of a square that are needed for
van Kampen: gluing functions on vertices and gluing edge cocycles.
The gluing criteria are invariant under replacements inducing
bijections on the data being glued.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle

/-- A matching pair of sections lifts to a unique section. -/
structure Glues {A B D P : Type*} (t : B → A) (l : D → A) (r : P → B) (b : P → D) : Prop where
  /-- Compatible sections can be glued. -/
  lift : ∀ x y, t x = l y → ∃ p, r p = x ∧ b p = y
  /-- Agreement on both pieces detects equality. -/
  ext : ∀ {p q}, r p = r q → b p = b q → p = q

/-- Replacing one piece and the union by objects with the same sections
preserves the gluing property. -/
theorem Glues.of_restriction {A B B' D P P' : Type*}
    {t : B → A} {t' : B' → A} {l : D → A} {r : P → B} {r' : P' → B'}
    {b : P → D} {b' : P' → D} {i : B → B'} {j : P → P'}
    (h : Glues t' l r' b') (hi : Function.Injective i) (hj : Function.Bijective j)
    (ht : ∀ x, t' (i x) = t x) (hr : ∀ p, r' (j p) = i (r p)) (hb : ∀ p, b' (j p) = b p) :
    Glues t l r b where
  lift x y e := by
    obtain ⟨q, hq, hy⟩ := h.lift (i x) y ((ht x).trans e)
    obtain ⟨p, rfl⟩ := hj.surjective q
    exact ⟨p, hi ((hr p).symm.trans hq), (hb p).symm.trans hy⟩
  ext {p q} e e' := hj.injective (h.ext
    ((hr p).trans ((congrArg i e).trans (hr q).symm))
    ((hb p).trans (e'.trans (hb q).symm)))

variable {G : Type v} [Group G] {A B D P : SSet.{u}}
  {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}

/-- Restriction of a function on the simplices of dimension `n`. -/
def restrictLabel {M : Type v} (n : ℕ) (f : A ⟶ B) (a : B _⦋n⦌ → M) : A _⦋n⦌ → M :=
  a ∘ f.app (op ⦋n⦌)

/-- Edge transport and changes of frame glue in the specified square. -/
structure Gluing (G : Type v) [Group G] (t : A ⟶ B) (l : A ⟶ D) (r : B ⟶ P) (b : D ⟶ P) :
    Prop where
  /-- Vertex labels glue. -/
  vertices : Glues (restrictLabel (M := G) 0 t) (restrictLabel 0 l)
    (restrictLabel 0 r) (restrictLabel 0 b)
  /-- Multiplicative edge labels glue. -/
  cocycles : Glues (fun c : EdgeCocycle G B ↦ c.pullback t)
    (fun c : EdgeCocycle G D ↦ c.pullback l) (fun c : EdgeCocycle G P ↦ c.pullback r)
    (fun c : EdgeCocycle G P ↦ c.pullback b)

/-- On a square with gluing, the change of frame equation can be checked on the pieces. -/
theorem Gluing.intertwines (h : Gluing G t l r b)
    {c d : EdgeCocycle G P} {a : P _⦋0⦌ → G}
    (hr : (c.pullback r).Intertwines (d.pullback r) (restrictLabel 0 r a))
    (hb : (c.pullback b).Intertwines (d.pullback b) (restrictLabel 0 b a)) :
    c.Intertwines d a := by
  have e : d = c.change a := h.cocycles.ext
    (hr.eq_change.trans (change_pullback r c a).symm)
    (hb.eq_change.trans (change_pullback b c a).symm)
  exact e.symm ▸ c.intertwines_change a

/-- Recover gluing from subcomplexes carrying the same vertices and edge cocycles. -/
theorem Gluing.of_restriction {B' P' : SSet.{u}}
    {t' : A ⟶ B'} {r' : B' ⟶ P'} {b' : D ⟶ P'} (h : Gluing G t' l r' b')
    (i : B' ⟶ B) (j : P' ⟶ P)
    (hi : Function.Bijective (i.app (op ⦋0⦌))) (hj : Function.Bijective (j.app (op ⦋0⦌)))
    (hi' : Function.Injective (fun c : EdgeCocycle G B ↦ c.pullback i))
    (hj' : Function.Bijective (fun c : EdgeCocycle G P ↦ c.pullback j))
    (ht : t' ≫ i = t) (hr : r' ≫ j = i ≫ r) (hb : b' ≫ j = b) :
    Gluing G t l r b := by
  have v {K L : SSet.{u}} (p : K ⟶ L) (hp : Function.Bijective (p.app (op ⦋0⦌))) :
      Function.Bijective (restrictLabel (M := G) 0 p) :=
    ((Equiv.ofBijective _ hp).symm.arrowCongr (Equiv.refl G)).bijective
  refine ⟨h.vertices.of_restriction (v i hi).injective (v j hj) ?_ ?_ ?_,
    h.cocycles.of_restriction hi' hj' ?_ ?_ ?_⟩
  · exact fun x ↦ congrArg (fun a ↦ restrictLabel 0 a x) ht
  · exact fun x ↦ congrArg (fun a ↦ restrictLabel 0 a x) hr
  · exact fun x ↦ congrArg (fun a ↦ restrictLabel 0 a x) hb
  · exact fun x ↦ congrArg x.pullback ht
  · exact fun x ↦ congrArg x.pullback hr
  · exact fun x ↦ congrArg x.pullback hb

end EtaleHomotopy.EdgeCocycle
