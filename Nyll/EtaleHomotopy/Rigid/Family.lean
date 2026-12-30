/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.Product

/-!
# Rigid covers subject to finitely many maps

For each of finitely many maps from a common base, prescribe a rigid
cover of the target. There is a universal rigid cover admitting marked
maps to all the prescribed covers. The empty family gives a terminal
rigid cover over the base. Uniqueness of marked lifts forces all
projection equations once the lift exists.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace EtaleHomotopy

namespace RigidCover

variable {P : PointFamily.{u}} {J : Type v} {X U : J → Scheme.{u}}
  {p : ∀ j, U j ⟶ X j} {W Z : Scheme.{u}} {r : W ⟶ Z}

/-- A universal rigid cover for a family of maps from a common base. -/
structure IsFamilyOver (c : RigidCover P r) (a : ∀ j, RigidCover P (p j))
    (f : ∀ j, Z ⟶ X j) (i : ∀ j, W ⟶ U j) : Prop where
  /-- The projection to each prescribed cover. -/
  proj : ∀ j, c.IsHom (a j) (f j) (i j)
  /-- Simultaneous marked factorization over a map on the total space. -/
  existsUnique_markedLift : ∀ {T S : Scheme.{u}} [IsLocallyNoetherian S] {s : T ⟶ S}
    (e : RigidCover P s) (d : T ⟶ Z) (k : ∀ j, T ⟶ U j),
    (∀ j, e.IsMarkedLift (a j) (d ≫ f j) (k j)) →
    ∃! t : T ⟶ W, e.IsMarkedLift c d t ∧ ∀ j, t ≫ i j = k j

namespace IsFamilyOver

variable {c : RigidCover P r} {a : ∀ j, RigidCover P (p j)}
  {f : ∀ j, Z ⟶ X j} {i : ∀ j, W ⟶ U j}
  {T S : Scheme.{u}} [IsLocallyNoetherian S] {s : T ⟶ S}

/-- Factorization for a family, stated using equations on marked geometric points. -/
theorem existsUnique_lift_over (h : c.IsFamilyOver a f i)
    (e : RigidCover P s) (d : T ⟶ Z) (k : ∀ j, T ⟶ U j)
    (hk : ∀ j, k j ≫ p j = d ≫ f j)
    (hm : ∀ j, ∀ {m : P.ι} (x : P.spec m ⟶ S),
      e.lift x ≫ k j = (a j).lift (e.lift x ≫ d ≫ f j)) :
    ∃! t : T ⟶ W, t ≫ r = d ∧
      (∀ {m : P.ι} (x : P.spec m ⟶ S), e.lift x ≫ t = c.lift (e.lift x ≫ d)) ∧
      ∀ j, t ≫ i j = k j := by
  obtain ⟨t, ⟨ht, ht'⟩, _⟩ := h.existsUnique_markedLift e d k (fun j => ⟨hk j, hm j⟩)
  exact ⟨t, ⟨ht.comm, ht.lift_comp, ht'⟩, fun _ h' =>
    (show e.IsMarkedLift c d _ from ⟨h'.1, h'.2.1⟩).unique ht⟩

/-- Factorization when the source maps lie over a morphism between the bases. -/
theorem existsUnique_lift (h : c.IsFamilyOver a f i)
    (e : RigidCover P s) (d : S ⟶ Z) (k : ∀ j, T ⟶ U j)
    (hk : ∀ j, e.IsHom (a j) (d ≫ f j) (k j)) :
    ∃! t : T ⟶ W, e.IsHom c d t ∧ ∀ j, t ≫ i j = k j := by
  obtain ⟨t, ⟨ht, ht'⟩, _⟩ := h.existsUnique_markedLift e (s ≫ d) k
    (fun j => by rw [Category.assoc]; exact (hk j).isMarkedLift)
  exact ⟨t, ⟨ht.isHom, ht'⟩, fun _ h' => h'.1.unique ht.isHom⟩

end IsFamilyOver

/-- The rigidification of the identity is terminal over the base. -/
theorem exists_terminal (P : PointFamily.{u}) (Z : Scheme.{u}) [IsLocallyNoetherian Z] :
    ∃ (W : Scheme.{u}) (r : W ⟶ Z) (c : RigidCover P r),
      ∀ {T S : Scheme.{u}} [IsLocallyNoetherian S] {s : T ⟶ S}
        (e : RigidCover P s) (d : T ⟶ Z), ∃! t : T ⟶ W, e.IsMarkedLift c d t := by
  obtain ⟨W, r, c, g, h⟩ := exists_rigidification (P := P) (𝟙 Z) (fun x => x)
    (fun x => Category.comp_id x)
  refine ⟨W, r, c, ?_⟩
  intro T S _ s e d
  obtain ⟨t, ⟨ht, _⟩, _⟩ := h.existsUnique_markedLift e d d (Category.comp_id _) (fun _ => rfl)
  exact ⟨t, ht, fun _ h' => h'.unique ht⟩

private theorem exists_family_finset [IsLocallyNoetherian Z]
    (a : ∀ j, RigidCover P (p j)) (f : ∀ j, Z ⟶ X j) (I : Finset J) :
    ∃ (W : Scheme.{u}) (r : W ⟶ Z) (c : RigidCover P r),
      (∀ j ∈ I, ∃ i : W ⟶ U j, c.IsHom (a j) (f j) i) ∧
      ∀ {T S : Scheme.{u}} [IsLocallyNoetherian S] {s : T ⟶ S}
        (e : RigidCover P s) (d : T ⟶ Z),
        (∀ j ∈ I, ∃ k : T ⟶ U j, e.IsMarkedLift (a j) (d ≫ f j) k) →
        ∃ t : T ⟶ W, e.IsMarkedLift c d t := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨W, r, c, hc⟩ := exists_terminal P Z
    exact ⟨W, r, c, fun j hj => (Finset.notMem_empty j hj).elim,
      fun e d _ => (hc e d).exists⟩
  | @insert j I _ ih =>
    obtain ⟨W, r, c, hi, hl⟩ := ih
    obtain ⟨A, t, b, v, w, h⟩ := c.exists_product_over (a j) (𝟙 Z) (f j)
    refine ⟨A, t, b, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨w, h.snd⟩
      obtain ⟨i, he⟩ := hi k hk
      exact ⟨v ≫ i, by simpa only [Category.id_comp] using h.fst.comp he⟩
    · intro T S _ s e d hk
      obtain ⟨k, hk'⟩ := hl e d (fun i hi => hk i (Finset.mem_insert_of_mem hi))
      obtain ⟨l, hl'⟩ := hk j (Finset.mem_insert_self j I)
      obtain ⟨u, ⟨hu, _⟩, _⟩ := h.existsUnique_markedLift e d k l
        (by rw [Category.comp_id]; exact hk') hl'
      exact ⟨u, hu⟩

/-- Existence of a universal rigid family over any fixed locally noetherian
base, including the empty family. -/
theorem exists_family_over [Finite J] [IsLocallyNoetherian Z]
    (a : ∀ j, RigidCover P (p j)) (f : ∀ j, Z ⟶ X j) :
    ∃ (W : Scheme.{u}) (r : W ⟶ Z) (c : RigidCover P r) (i : ∀ j, W ⟶ U j),
      c.IsFamilyOver a f i := by
  let := Fintype.ofFinite J
  obtain ⟨W, r, c, hi, hl⟩ := exists_family_finset a f Finset.univ
  choose i hi' using fun j => hi j (Finset.mem_univ _)
  refine ⟨W, r, c, i, hi', ?_⟩
  intro T S _ s e d k hk
  obtain ⟨u, hu⟩ := hl e d (fun j _ => ⟨k j, hk j⟩)
  exact ⟨u, ⟨hu, fun j => (hu.comp (hi' j)).unique (hk j)⟩, fun _ h => h.1.unique hu⟩

end RigidCover

end EtaleHomotopy
