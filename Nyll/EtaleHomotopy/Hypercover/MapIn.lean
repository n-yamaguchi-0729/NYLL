/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Successor

/-!
# Extending rigid morphisms into a new layer

The top matching square and pointedness force compatibility with every
operator whose source or target is in the new degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidDiagram.Layer

variable {P : PointFamily.{u}} {X Y : Scheme.{u}} {n m k : ℕ} {f : X ⟶ Y}
  {A : RigidDiagram P X (belowDegree (n + 1))} {V : RigidDiagram P Y (belowDegree n)}
  {L : V.Layer}

/-- Extension data for a map into a new rigid covering. -/
structure MapIn (L : V.Layer) (A : RigidDiagram P X (belowDegree (n + 1))) (f : X ⟶ Y) where
  /-- The old morphism. -/
  prior : A.init.Hom V f
  /-- The proposed last component. -/
  last : A.last ⟶ L.obj
  /-- Compatibility with the matching map and its marked points. -/
  square : A.lastCover.IsHom L.cover prior.matchingMap last

namespace MapIn

variable (φ : L.MapIn A f)

@[reassoc]
theorem last_π : φ.last ≫ L.p ≫ V.matchingπ = A.π n (Nat.lt_succ_self _) ≫ f := by
  rw [← Category.assoc, φ.square.comm, Category.assoc, EtaleDiagram.Hom.matchingMap_π,
    A.lastProjection_π_assoc]

@[reassoc]
theorem map_app (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) :
    A.map a (Nat.lt_succ_of_lt hm) (Nat.lt_succ_self _) ≫ φ.prior.app m hm =
      φ.last ≫ L.down a hm := by
  rw [down, ← Category.assoc, φ.square.comm, Category.assoc,
    EtaleDiagram.Hom.matchingMap_face, A.lastProjection_face_assoc a hm]
  rfl

@[reassoc]
theorem map_last_of_epi (hA : A.Pointed) (a : ⦋n⦌ ⟶ ⦋m⦌) [Epi a] (hm : m < n) :
    A.map a (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hm) ≫ φ.last =
      φ.prior.app m hm ≫ L.degeneracy a hm := by
  refine RigidCover.Preserves.unique
    (RigidCover.Preserves.comp (hA a _ _) φ.square.preserves)
    (RigidCover.Preserves.comp (φ.prior.preserves m hm) (L.preserves a hm)) ?_
  erw [Category.assoc, φ.square.comm, A.map_lastProjection_assoc a hm,
    φ.prior.induced_matchingMap a hm, Category.assoc, L.degeneracy_p a hm]
  rfl

@[reassoc]
theorem map_last (hA : A.Pointed) (a : ⦋n⦌ ⟶ ⦋m⦌) (hm : m < n) :
    A.map a (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hm) ≫ φ.last =
      φ.prior.app m hm ≫ L.up a hm := by
  have hi := image_lt a hm
  have e := A.map_comp (factorThruImage a) (image.ι a) (Nat.lt_succ_self _)
    (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hm)
  rw [image.fac] at e
  erw [e, Category.assoc, φ.map_last_of_epi hA, up,
    φ.prior.naturality_assoc (image.ι a) hi hm]

@[reassoc]
theorem endMap_last (hA : A.Pointed) (a : ⦋n⦌ ⟶ ⦋n⦌) :
    A.map a (Nat.lt_succ_self _) (Nat.lt_succ_self _) ≫ φ.last =
      φ.last ≫ L.endMap a := by
  by_cases e : a = 𝟙 _
  · rw [e, endMap_id, A.map_id, Category.id_comp, Category.comp_id]
  have hi := end_factor a e
  have fac := A.map_comp (factorThruImage a) (image.ι a) (Nat.lt_succ_self _)
    (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _)
  rw [image.fac] at fac
  rw [fac, Category.assoc, φ.map_last hA _ hi, L.endMap_factor _ _ (image.fac a) hi]
  erw [← Category.assoc, φ.map_app (image.ι a) hi, Category.assoc]

/-- The component in a chosen position. -/
def app {m : ℕ} (s : Position n m) (hm : m < n + 1) : A.obj m hm ⟶ L.level s :=
  match s, hm with
  | .old hi, _ => φ.prior.app _ hi
  | .top, _ => φ.last

theorem app_π (s : Position n m) (hm : m < n + 1) :
    φ.app s hm ≫ L.structural s = A.π m hm ≫ f := by
  cases s with
  | old hi => exact φ.prior.w _ hi
  | top => exact φ.last_π

theorem preserves (s : Position n m) (hm : m < n + 1) :
    (A.cover m hm).Preserves (L.rigid s) (φ.app s hm) := by
  cases s with
  | old hi => exact φ.prior.preserves _ hi
  | top => exact φ.square.preserves

theorem naturality (hA : A.Pointed) (a : ⦋m⦌ ⟶ ⦋k⦌) (s : Position n m) (t : Position n k)
    (hm : m < n + 1) (hk : k < n + 1) :
    A.map a hm hk ≫ φ.app s hm = φ.app t hk ≫ L.action a s t := by
  cases s <;> cases t
  · exact φ.prior.naturality a ‹m < n› ‹k < n›
  · exact φ.map_app a _
  · exact φ.map_last hA a _
  · exact φ.endMap_last hA a

/-- Extend a map to the new truncation. -/
def hom (hv : V.Pointed) (hA : A.Pointed) : A.Hom (L.extend hv) f where
  app m hm := φ.app (position m hm) hm
  w m hm := φ.app_π (position m hm) hm
  naturality a hm hk := φ.naturality hA a (position _ hm) (position _ hk) hm hk
  preserves m hm := RigidCover.Preserves.trans_right (φ.preserves (position m hm) hm)
    (L.preserves_actual hv (position m hm) (fun i hi => position i (Nat.lt_trans hi hm)))

end MapIn

end RigidDiagram.Layer

end EtaleHomotopy
