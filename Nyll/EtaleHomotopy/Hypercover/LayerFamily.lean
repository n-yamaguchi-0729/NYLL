/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.MapIn
public import Nyll.EtaleHomotopy.Hypercover.MapOut
public import Nyll.EtaleHomotopy.Rigid.Family

/-!
# Constructing the next matching cover for a finite family

The maps out of the old diagram give maps of matching schemes. A rigid
family over these maps has pointed lifts of *all* degeneracies. These lifts
give a new layer and extend each projection.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy

namespace RigidDiagram

variable {P : PointFamily.{u}} {X Z : Scheme.{u}} {n m : ℕ} {J : Type v}
  {Y : J → Scheme.{u}} {f : ∀ j, X ⟶ Y j}
  {U : RigidDiagram P X (belowDegree n)}
  {B : ∀ j, RigidDiagram P (Y j) (belowDegree (n + 1))}

instance matching_locallyNoetherian [IsLocallyNoetherian X]
    (U : EtaleDiagram X (belowDegree n)) : IsLocallyNoetherian U.matching :=
  LocallyOfFiniteType.isLocallyNoetherian U.matchingπ

/-- The prescribed map from a lower simplex of the source to the last degree of a target
is pointed over the induced map on matching objects. -/
theorem marked_degeneracy_to {Y : Scheme.{u}} {f : X ⟶ Y}
    {B : RigidDiagram P Y (belowDegree (n + 1))} (φ : U.Hom B.init f) (hb : B.Pointed)
    (a : ⦋n⦌ ⟶ ⦋m⦌) [Epi a] (hm : m < n) :
    (U.cover m hm).IsMarkedLift B.lastCover (U.induced a hm ≫ φ.matchingMap)
      (φ.app m hm ≫ B.map a (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hm)) := by
  have e : (φ.app m hm ≫ B.map a (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hm)) ≫
      B.lastProjection = U.induced a hm ≫ φ.matchingMap := by
    erw [Category.assoc, B.map_lastProjection a hm, φ.induced_matchingMap]
  refine ⟨e, ?_⟩
  intro i x
  rw [← e]
  exact RigidCover.Preserves.comp (φ.preserves m hm)
    (hb a (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hm)) x

/-- A rigid family over the maps on matching schemes carries pointed lifts of degeneracies. -/
theorem exists_pointed_degeneracy [IsLocallyNoetherian X]
    (φ : ∀ j, U.Hom (B j).init (f j)) (hb : ∀ j, (B j).Pointed)
    {W : Scheme.{u}} {p : W ⟶ U.matching} {c : RigidCover P p} {g : ∀ j, W ⟶ (B j).last}
    (hc : c.IsFamilyOver (fun j => (B j).lastCover) (fun j => (φ j).matchingMap) g)
    (a : ⦋n⦌ ⟶ ⦋m⦌) [Epi a] (hm : m < n) :
    ∃ u : U.obj m hm ⟶ W, u ≫ p = U.induced a hm ∧ (U.cover m hm).Preserves c u := by
  obtain ⟨u, ⟨hu, _⟩, _⟩ := hc.existsUnique_markedLift (U.cover m hm) (U.induced a hm)
    (fun j => (φ j).app m hm ≫ (B j).map a (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hm))
    (fun j => marked_degeneracy_to (φ j) (hb j) a hm)
  refine ⟨u, hu.comm, ?_⟩
  intro i x
  rw [hu.comm, hu.lift_comp]

/-- A universal family of rigid covers over the matching maps can be taken as a new layer. -/
theorem exists_layer_family [IsLocallyNoetherian X] [Finite J]
    (φ : ∀ j, U.Hom (B j).init (f j)) (hb : ∀ j, (B j).Pointed) :
    ∃ (L : U.Layer) (g : ∀ j, L.obj ⟶ (B j).last),
      L.cover.IsFamilyOver (fun j => (B j).lastCover) (fun j => (φ j).matchingMap) g := by
  obtain ⟨W, p, c, g, hc⟩ := RigidCover.exists_family_over
    (fun j => (B j).lastCover) (fun j => (φ j).matchingMap)
  have h (m : ℕ) (a : ⦋n⦌ ⟶ ⦋m⦌) [Epi a] (hm : m < n) :=
    exists_pointed_degeneracy φ hb hc a hm
  let L : U.Layer :=
    { obj := W
      p := p
      cover := c
      degeneracy := fun a _ hm => (h _ a hm).choose
      degeneracy_p := fun a _ hm => (h _ a hm).choose_spec.1
      preserves := fun a _ hm => (h _ a hm).choose_spec.2 }
  exact ⟨L, g, hc⟩

/-- The last component of a rigid morphism lies over the map obtained by truncation. -/
theorem Hom.last_isHom {Y : Scheme.{u}} {f : X ⟶ Y}
    {A : RigidDiagram P X (belowDegree (n + 1))}
    {B : RigidDiagram P Y (belowDegree (n + 1))} (φ : A.Hom B f) :
    A.lastCover.IsHom B.lastCover (φ.cut (Nat.le_succ n)).matchingMap
      (φ.app n (Nat.lt_succ_self _)) :=
  φ.isHom n (Nat.lt_succ_self _)

/-- Intertwining of last comparisons is independent of the choice of the lower map. -/
theorem layer_lift_condition {Y : Scheme.{u}} {f : X ⟶ Y} {e : Z ⟶ X}
    {A : RigidDiagram P Z (belowDegree (n + 1))}
    {B : RigidDiagram P Y (belowDegree (n + 1))}
    (φ : U.Hom B.init f) (α : A.init.Hom U e) (β : A.Hom B (e ≫ f)) :
    A.lastCover.IsHom B.lastCover (α.matchingMap ≫ φ.matchingMap)
      (β.app n (Nat.lt_succ_self _)) := by
  have h : β.cut (Nat.le_succ n) = α.comp φ := Subsingleton.elim _ _
  have ht := β.last_isHom
  rw [h] at ht
  rw [← EtaleDiagram.Hom.matchingMap_comp]
  exact ht

end RigidDiagram

end EtaleHomotopy
