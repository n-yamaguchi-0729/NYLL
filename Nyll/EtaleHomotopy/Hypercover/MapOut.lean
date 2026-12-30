/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Successor

/-!
# Extending rigid morphisms out of a new layer

The matching square determines naturality for all face maps. For degeneracies
we use uniqueness of pointed lifts and then factor through images.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidDiagram.Layer

variable {P : PointFamily.{u}} {X Y : Scheme.{u}} {n m k : ℕ} {f : X ⟶ Y}
  {U : RigidDiagram P X (belowDegree n)} {B : RigidDiagram P Y (belowDegree (n + 1))}
  {L : U.Layer}

/-- A proposed extension of a map, with the top square a map of rigid coverings. -/
structure MapOut (L : U.Layer) (B : RigidDiagram P Y (belowDegree (n + 1))) (f : X ⟶ Y) where
  /-- The old morphism. -/
  prior : U.Hom B.init f
  /-- The proposed last component. -/
  last : L.obj ⟶ B.last
  /-- Compatibility with the matching map and its marked points. -/
  square : L.cover.IsHom B.lastCover prior.matchingMap last

namespace MapOut

variable (φ : L.MapOut B f)

@[reassoc]
theorem last_π : φ.last ≫ B.π n (Nat.lt_succ_self _) = L.p ≫ U.matchingπ ≫ f := by
  rw [← B.lastProjection_π, ← Category.assoc, φ.square.comm, Category.assoc,
    EtaleDiagram.Hom.matchingMap_π]

@[reassoc]
theorem down_app (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) :
    L.down a hm ≫ φ.prior.app m hm =
      φ.last ≫ B.map a (Nat.lt_succ_of_lt hm) (Nat.lt_succ_self _) := by
  rw [down, Category.assoc, ← EtaleDiagram.Hom.matchingMap_face,
    ← Category.assoc, ← φ.square.comm, Category.assoc]
  exact congrArg (φ.last ≫ ·) (B.lastProjection_face a hm)

@[reassoc]
theorem degeneracy_last (hB : B.Pointed) (a : ⦋n⦌ ⟶ ⦋m⦌) [Epi a] (hm : m < n) :
    L.degeneracy a hm ≫ φ.last =
      φ.prior.app m hm ≫ B.map a (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hm) := by
  refine RigidCover.Preserves.unique
    (RigidCover.Preserves.comp (L.preserves a hm) φ.square.preserves)
    (RigidCover.Preserves.comp (φ.prior.preserves m hm) (hB a _ _)) ?_
  rw [Category.assoc, φ.square.comm, L.degeneracy_p_assoc, φ.prior.induced_matchingMap]
  erw [Category.assoc, B.map_lastProjection]

@[reassoc]
theorem up_last (hB : B.Pointed) (a : ⦋n⦌ ⟶ ⦋m⦌) (hm : m < n) :
    L.up a hm ≫ φ.last =
      φ.prior.app m hm ≫ B.map a (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hm) := by
  have hi := image_lt a hm
  rw [up, Category.assoc, φ.degeneracy_last hB]
  erw [φ.prior.naturality_assoc (image.ι a) hi hm]
  have e := B.map_comp (factorThruImage a) (image.ι a) (Nat.lt_succ_self _)
    (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hm)
  rw [image.fac] at e
  exact congrArg (φ.prior.app m hm ≫ ·) e.symm

@[reassoc]
theorem endMap_last (hB : B.Pointed) (a : ⦋n⦌ ⟶ ⦋n⦌) :
    L.endMap a ≫ φ.last = φ.last ≫ B.map a (Nat.lt_succ_self _) (Nat.lt_succ_self _) := by
  by_cases e : a = 𝟙 _
  · rw [e, endMap_id, B.map_id, Category.id_comp, Category.comp_id]
  have hi := end_factor a e
  rw [L.endMap_factor _ _ (image.fac a) hi, Category.assoc, φ.up_last hB]
  erw [φ.down_app_assoc (image.ι a) hi, Category.assoc, ← B.map_comp, image.fac]

/-- The component in a chosen position. -/
def app {m : ℕ} (s : Position n m) (hm : m < n + 1) : L.level s ⟶ B.obj m hm :=
  match s, hm with
  | .old hi, _ => φ.prior.app _ hi
  | .top, _ => φ.last

theorem app_π (s : Position n m) (hm : m < n + 1) :
    φ.app s hm ≫ B.π m hm = L.structural s ≫ f := by
  cases s with
  | old hi => exact φ.prior.w _ hi
  | top => exact φ.last_π.trans (Category.assoc _ _ _).symm

theorem preserves (s : Position n m) (hm : m < n + 1) :
    (L.rigid s).Preserves (B.cover m hm) (φ.app s hm) := by
  cases s with
  | old hi => exact φ.prior.preserves _ hi
  | top => exact φ.square.preserves

theorem naturality (hB : B.Pointed) (a : ⦋m⦌ ⟶ ⦋k⦌) (s : Position n m) (t : Position n k)
    (hm : m < n + 1) (hk : k < n + 1) :
    L.action a s t ≫ φ.app s hm = φ.app t hk ≫ B.map a hm hk := by
  cases s <;> cases t
  · exact φ.prior.naturality a ‹m < n› ‹k < n›
  · exact φ.down_app a _
  · exact φ.up_last hB a _
  · exact φ.endMap_last hB a

/-- Extension of rigid maps to the new truncation. -/
def hom (hu : U.Pointed) (hB : B.Pointed) : (L.extend hu).Hom B f where
  app m hm := φ.app (position m hm) hm
  w m hm := φ.app_π (position m hm) hm
  naturality a hm hk := φ.naturality hB a (position _ hm) (position _ hk) hm hk
  preserves m hm := RigidCover.Preserves.trans_left
    (L.actual_preserves hu (position m hm) (fun i hi => position i (Nat.lt_trans hi hm)))
    (φ.preserves (position m hm) hm)

end MapOut

end RigidDiagram.Layer

end EtaleHomotopy
