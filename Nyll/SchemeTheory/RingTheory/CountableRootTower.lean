/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.RingTheory.AdjoinRoot
public import StacksFrontier.RingTheory.AbsolutelyIntegrallyClosed
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Data.Nat.Pairing
import Mathlib.RingTheory.Polynomial.Basic
import Nyll.SchemeTheory.RingTheory.Henselian.FilteredColimit

/-!
# A countable tower of root adjunctions

For a countable noetherian ring, one can construct an absolutely integrally
closed algebra by adjoining **one** root of a monic polynomial of positive
degree at a time. The intermediate rings are still noetherian. This allows
descent arguments which need a monogenic presentation at every step.

At stage `n` use the pair `(i,j) = Nat.unpair n` and adjoin a root of the
image of the `j`th polynomial over stage `i`. Since `i ≤ n`, this list is
already available. No compatibility of the enumerations is required.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Polynomial

namespace CountableRootTower

universe u

private abbrev Monics (A : Type u) [CommRing A] :=
  {f : A[X] // f.Monic ∧ 0 < f.natDegree}

private lemma countable_polynomial (A : Type u) [CommRing A] [Countable A] :
    Countable A[X] :=
  Cardinal.mk_le_aleph0_iff.mp
    (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))

private lemma enumeration (A : Type u) [CommRing A] [Nontrivial A] [Countable A] :
    ∃ f : ℕ → Monics A, Function.Surjective f := by
  have := countable_polynomial A
  have : Nonempty (Monics A) := ⟨⟨X, monic_X, by rw [natDegree_X]; exact Nat.zero_lt_one⟩⟩
  exact exists_surjective_nat _

private structure Stage where
  A : CommRingCat.{u}
  [nontrivial : Nontrivial A]
  [countable : Countable A]
  [noetherian : IsNoetherianRing A]
  list : ℕ → ℕ → Monics A

attribute [local instance] Stage.nontrivial Stage.countable Stage.noetherian

private def Stage.polynomial (s : Stage) (n : ℕ) : Monics s.A :=
  s.list (Nat.unpair n).1 (Nat.unpair n).2

private def transport {A B : Type u} [CommRing A] [CommRing B] [Nontrivial B]
    (φ : A →+* B) (f : Monics A) : Monics B :=
  ⟨f.val.map φ, f.property.1.map φ, by rw [f.property.1.natDegree_map]; exact f.property.2⟩

private def Stage.next (s : Stage) (n : ℕ) : Stage := by
  let f := s.polynomial n
  let B := AdjoinRoot f.val
  have : Nontrivial B := (AdjoinRoot.nontrivial_iff_of_monic f.property.1).mpr
    (natDegree_pos_iff_degree_pos.mp f.property.2)
  have := countable_polynomial s.A
  have : Countable B := (AdjoinRoot.mk_surjective (g := f.val)).countable
  have := Algebra.FiniteType.isNoetherianRing s.A B
  exact {
    A := CommRingCat.of B
    nontrivial := ‹Nontrivial B›
    countable := ‹Countable B›
    noetherian := ‹IsNoetherianRing B›
    list := fun i j ↦ if i = n + 1 then (enumeration B).choose j
      else transport (AdjoinRoot.of f.val) (s.list i j) }

variable (R : Type u) [CommRing R] [Nontrivial R] [Countable R] [IsNoetherianRing R]

private def stage : ℕ → Stage.{u}
  | 0 => {
      A := CommRingCat.of R
      nontrivial := ‹Nontrivial R›
      countable := ‹Countable R›
      noetherian := ‹IsNoetherianRing R›
      list := fun _ ↦ (enumeration R).choose }
  | n + 1 => (stage n).next n

private def step (n : ℕ) : (stage R n).A ⟶ (stage R (n + 1)).A :=
  CommRingCat.ofHom (AdjoinRoot.of ((stage R n).polynomial n).val)

private abbrev diagram : ULift.{u} ℕ ⥤ CommRingCat.{u} :=
  ULift.orderIso.monotone.functor ⋙ Functor.ofSequence (step R)

private lemma map_step (n : ℕ) :
    (diagram R).map (homOfLE (show ULift.up n ≤ ULift.up (n + 1) from Nat.le_succ n)) =
      step R n :=
  Functor.ofSequence_map_homOfLE_succ (step R) n

private lemma list_surjective (i : ℕ) : Function.Surjective ((stage R i).list i) := by
  cases i with
  | zero => exact (enumeration R).choose_spec
  | succ i =>
    intro f
    obtain ⟨j, hj⟩ := (enumeration ((stage R (i + 1)).A)).choose_spec f
    refine ⟨j, ?_⟩
    simp only [stage, Stage.next, ite_true]
    exact hj

private lemma list_map (i j n : ℕ) (hi : i ≤ n) :
    ((stage R (n + 1)).list i j).val = (((stage R n).list i j).val.map (step R n).hom) := by
  simp only [stage, Stage.next, ite_eq_right (show i ≠ n + 1 by omega)]
  rfl

private lemma map_step_comp (c : Cocone (diagram R)) (n : ℕ) :
    (c.ι.app (ULift.up n)).hom =
      (c.ι.app (ULift.up (n + 1))).hom.comp (step R n).hom := by
  have h := c.w (homOfLE (show ULift.up n ≤ ULift.up (n + 1) from Nat.le_succ n))
  rw [map_step] at h
  exact congrArg CommRingCat.Hom.hom h.symm

private lemma list_colimit (c : Cocone (diagram R)) (i j n : ℕ) (hi : i ≤ n) :
    ((stage R n).list i j).val.map (c.ι.app (ULift.up n)).hom =
      ((stage R i).list i j).val.map (c.ι.app (ULift.up i)).hom := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hin ih =>
    erw [list_map R i j n hin, Polynomial.map_map, ← map_step_comp]
    exact ih

private lemma root_at_step (c : Cocone (diagram R)) (n : ℕ) :
    ∃ z : c.pt, (((stage R n).polynomial n).val.map (c.ι.app (ULift.up n)).hom).eval z = 0 := by
  let f := ((stage R n).polynomial n).val
  let g : AdjoinRoot f →+* c.pt := (c.ι.app (ULift.up (n + 1))).hom
  refine ⟨g (AdjoinRoot.root f), ?_⟩
  rw [map_step_comp]
  change (f.map (g.comp (AdjoinRoot.of f))).eval (g (AdjoinRoot.root f)) = _
  rw [← Polynomial.map_map, eval_map, eval₂_at_apply, eval_map]
  rw [AdjoinRoot.eval₂_root, map_zero]

private lemma absolutelyIntegrallyClosed (c : Cocone (diagram R)) (hc : IsColimit c) :
    IsAbsolutelyIntegrallyClosed c.pt := by
  apply isAbsolutelyIntegrallyClosed_of_exists_root
  intro f hf hd
  obtain ⟨⟨i⟩, q, hq, rfl⟩ :=
    CommRingCat.monic_exists_representative_of_isColimit (diagram R) c hc f hf
  have hdq : 0 < q.natDegree := hd.trans natDegree_map_le
  obtain ⟨j, hj⟩ := list_surjective R i ⟨q, hq, hdq⟩
  have he := list_colimit R c i j _ (Nat.left_le_pair i j)
  rw [hj] at he
  have hr := root_at_step R c (Nat.pair i j)
  simp only [Stage.polynomial, Nat.unpair_pair, he] at hr
  exact hr

private def fromBase (n : ℕ) : R →+* (stage R n).A :=
  ((diagram R).map (homOfLE (show ULift.up 0 ≤ ULift.up n from Nat.zero_le n))).hom

private lemma fromBase_succ (n : ℕ) :
    fromBase R (n + 1) = (step R n).hom.comp (fromBase R n) := by
  have h := (diagram R).map_comp (homOfLE (show ULift.up 0 ≤ ULift.up n from Nat.zero_le n))
    (homOfLE (show ULift.up n ≤ ULift.up (n + 1) from Nat.le_succ n))
  rw [map_step] at h
  exact congrArg CommRingCat.Hom.hom h

/-- A property of an algebra map out of a countable noetherian ring follows
by descent along monic root adjunctions if it holds at some finite stage
whenever the sequential colimit is absolutely integrally closed. -/
theorem induction (P : ∀ (S : Type u) [CommRing S], (R →+* S) → Prop)
    (descend : ∀ (S : Type u) [CommRing S] [IsNoetherianRing S] (g : R →+* S)
      (f : S[X]), f.Monic → 0 < f.natDegree →
        P (AdjoinRoot f) ((AdjoinRoot.of f).comp g) → P S g)
    (limit : ∀ (D : ULift.{u} ℕ ⥤ CommRingCat.{u}) (e : R →+* D.obj (ULift.up 0)),
      IsAbsolutelyIntegrallyClosed (colimit D : CommRingCat.{u}) → ∃ n : ℕ, P (D.obj (ULift.up n))
        ((D.map (homOfLE (show ULift.up 0 ≤ ULift.up n from Nat.zero_le n))).hom.comp e)) :
    P R (RingHom.id R) := by
  obtain ⟨n, hn⟩ := limit (diagram R) (RingHom.id R)
    (absolutelyIntegrallyClosed R _ (colimit.isColimit _))
  change P (stage R n).A (fromBase R n) at hn
  induction n with
  | zero =>
    have e : fromBase R 0 = RingHom.id R := by
      exact congrArg CommRingCat.Hom.hom ((diagram R).map_id (ULift.up 0))
    rw [e] at hn
    exact hn
  | succ n ih =>
    let f := (stage R n).polynomial n
    rw [fromBase_succ] at hn
    exact ih (descend (stage R n).A (fromBase R n) f.val f.property.1 f.property.2 hn)

end CountableRootTower
