/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.MarkedLift

/-!
# Rigid pullbacks

Pull back the underlying étale morphism and rigidify it using the
induced geometric lifts. Different points of the new base may map to
the same point of the old base, so copies of a component can be needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

namespace RigidCover

variable {P : PointFamily.{u}} {U V X Y : Scheme.{u}}
  {p : U ⟶ X} {q : V ⟶ Y}

/-- A rigid map universal among rigid maps covering a given change of
base. Only the source base in the universal property must be locally
noetherian. -/
structure IsPullback (a : RigidCover P p) (b : RigidCover P q)
    (f : X ⟶ Y) (g : U ⟶ V) : Prop where
  /-- The map to the original cover. -/
  isHom : a.IsHom b f g
  /-- Marked maps factor uniquely, including those whose prescribed base
  map starts on the total space of the source. -/
  existsUnique_markedLift : ∀ {T Z : Scheme.{u}} [IsLocallyNoetherian Z] {s : T ⟶ Z}
    (c : RigidCover P s) (d : T ⟶ X) (k : T ⟶ V), c.IsMarkedLift b (d ≫ f) k →
      ∃! u : T ⟶ U, c.IsMarkedLift a d u ∧ u ≫ g = k

variable {a : RigidCover P p} {b : RigidCover P q} {f : X ⟶ Y} {g : U ⟶ V}

/-- The rigid pullback universal property with base map on the total space. -/
theorem IsPullback.existsUnique_lift_over (h : a.IsPullback b f g)
    {T Z : Scheme.{u}} [IsLocallyNoetherian Z] {s : T ⟶ Z}
    (c : RigidCover P s) (d : T ⟶ X) (k : T ⟶ V) (hk : k ≫ q = d ≫ f)
    (hm : ∀ {i : P.ι} (x : P.spec i ⟶ Z), c.lift x ≫ k = b.lift (c.lift x ≫ d ≫ f)) :
    ∃! u : T ⟶ U, u ≫ p = d ∧
      (∀ {i : P.ι} (x : P.spec i ⟶ Z), c.lift x ≫ u = a.lift (c.lift x ≫ d)) ∧
      u ≫ g = k := by
  obtain ⟨u, ⟨hu, hu'⟩, _⟩ := h.existsUnique_markedLift c d k ⟨hk, hm⟩
  exact ⟨u, ⟨hu.comm, hu.lift_comp, hu'⟩, fun _ h' =>
    (show c.IsMarkedLift a d _ from ⟨h'.1, h'.2.1⟩).unique hu⟩

/-- Isaksen, Proposition 5.5. Ordinary rigid morphisms factor uniquely
through the rigid pullback over the prescribed map of bases. -/
theorem IsPullback.existsUnique_lift (h : a.IsPullback b f g)
    {T Z : Scheme.{u}} [IsLocallyNoetherian Z] {s : T ⟶ Z}
    (c : RigidCover P s) (e : Z ⟶ X) (k : T ⟶ V) (hk : c.IsHom b (e ≫ f) k) :
    ∃! u : T ⟶ U, c.IsHom a e u ∧ u ≫ g = k := by
  have hk' : c.IsMarkedLift b ((s ≫ e) ≫ f) k := by
    rw [Category.assoc]
    exact hk.isMarkedLift
  obtain ⟨u, ⟨hu, hu'⟩, _⟩ := h.existsUnique_markedLift c (s ≫ e) k hk'
  exact ⟨u, ⟨hu.isHom, hu'⟩, fun _ h' => h'.1.unique hu.isHom⟩

/-- Rigid pullbacks exist along every morphism from a locally noetherian scheme. -/
theorem exists_pullback [IsLocallyNoetherian X] (b : RigidCover P q) (f : X ⟶ Y) :
    ∃ (W : Scheme.{u}) (r : W ⟶ X) (a : RigidCover P r) (g : W ⟶ V),
      a.IsPullback b f g := by
  have := b.etale
  have := b.separated
  let l {i : P.ι} (x : P.spec i ⟶ X) : P.spec i ⟶ pullback f q :=
    pullback.lift x (b.lift (x ≫ f)) (b.lift_comp _).symm
  have hl {i : P.ι} (x : P.spec i ⟶ X) : l x ≫ pullback.fst f q = x :=
    pullback.lift_fst _ _ _
  have hl' {i : P.ι} (x : P.spec i ⟶ X) : l x ≫ pullback.snd f q = b.lift (x ≫ f) :=
    pullback.lift_snd _ _ _
  obtain ⟨W, r, a, w, hw⟩ := exists_rigidification (P := P) (pullback.fst f q) l hl
  refine ⟨W, r, a, w ≫ pullback.snd f q, ?_, ?_⟩
  · constructor
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hw.comm]
    · intro i x
      rw [← Category.assoc, hw.lift_comp, hl']
  · intro T Z _ s c e k hk
    let d : T ⟶ pullback f q :=
      pullback.lift e k hk.comm.symm
    have hd : d ≫ pullback.fst f q = e := pullback.lift_fst _ _ _
    have hd' : d ≫ pullback.snd f q = k := pullback.lift_snd _ _ _
    have hm {i : P.ι} (z : P.spec i ⟶ Z) : c.lift z ≫ d = l (c.lift z ≫ e) := by
      apply pullback.hom_ext
      · rw [Category.assoc, hd, hl]
      · rw [Category.assoc, hd', hk.lift_comp, hl', Category.assoc]
    obtain ⟨u, ⟨hu, hu'⟩, _⟩ := hw.existsUnique_markedLift c e d hd hm
    exact ⟨u, ⟨hu, by rw [← Category.assoc, hu', hd']⟩, fun _ h => h.1.unique hu⟩

end RigidCover

end EtaleHomotopy
