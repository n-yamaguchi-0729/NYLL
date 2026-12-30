/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.MatchingMap
public import Nyll.EtaleHomotopy.Tensor.Disjoint

/-!
# Base change and matching schemes

A map of augmented diagrams that is a pullback in each degree is a
pullback on matching schemes. In particular taking the matching scheme
commutes with a disjoint union of copies over the corresponding base.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

variable {X Y : Scheme.{u}} {f : X ⟶ Y} {n : ℕ} {U : EtaleDiagram X (belowDegree n)}
  {V : EtaleDiagram Y (belowDegree n)}

/-- The formation of matching schemes commutes with base change. -/
theorem Hom.isPullback_matching (φ : U.Hom V f)
    (h : ∀ m hm, IsPullback (U.π m hm) (φ.app m hm) f (V.π m hm)) :
    IsPullback U.matchingπ φ.matchingMap f V.matchingπ := by
  refine IsPullback.mk' φ.matchingMap_π.symm ?_ ?_
  · intro S r s hp hm
    refine matching_ext hp fun {m} a hmn => (h m hmn).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, face_π, hp]
    · rw [Category.assoc, Category.assoc, ← φ.matchingMap_face, ← Category.assoc, hm,
        Category.assoc]
  · intro S p v e
    have E {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) : p ≫ f = (v ≫ V.face a hm) ≫ V.π m hm := by
      rw [Category.assoc, face_π, e]
    let b : U.Boundary p :=
      { app := fun {m} a hm => (h m hm).lift _ _ (E a hm)
        w := fun {m} a hm => (h m hm).lift_fst _ _ _
        naturality := fun {l m} a d hl hm => by
          apply (h l hl).hom_ext
          · rw [Category.assoc, U.map_π, IsPullback.lift_fst, IsPullback.lift_fst]
          · rw [Category.assoc, φ.naturality, IsPullback.lift_snd_assoc,
              IsPullback.lift_snd, Category.assoc, V.face_map] }
    refine ⟨b.lift, b.lift_π, matching_ext ?_ fun {m} a hm => ?_⟩
    · rw [Category.assoc, φ.matchingMap_π, b.lift_π_assoc, e]
    · rw [Category.assoc, φ.matchingMap_face, b.lift_face_assoc]
      exact (h m hm).lift_snd _ _ _

variable {I : ℕ → Prop} {B : Type u}

/-- Take the same disjoint union in each degree and on the base. -/
def copies (U : EtaleDiagram X I) (B : Type u) : EtaleDiagram (Copies X B) I where
  obj n hn := Copies (U.obj n hn) B
  π n hn := Copies.repeatMap B (U.π n hn)
  etale _ _ := inferInstance
  map a hm hn := Copies.repeatMap B (U.map a hm hn)
  map_π a hm hn := by
    unfold Copies.repeatMap
    rw [← Copies.map_comp, U.map_π]
    rfl
  map_id n hn := by
    rw [U.map_id]
    exact Copies.map_id _ _
  map_comp a b hl hm hn := by
    unfold Copies.repeatMap
    rw [← Copies.map_comp, U.map_comp]
    rfl

/-- Inclusion of a copy of the whole augmented diagram. -/
def inclusion (U : EtaleDiagram X I) (b : B) : U.Hom (U.copies B) (Copies.ι X b) where
  app m hm := Copies.ι (U.obj m hm) b
  w m hm := by
    dsimp only [copies, Copies.repeatMap]
    rw [Copies.ι_map]
    rfl
  naturality a hm hn := by
    dsimp only [copies, Copies.repeatMap]
    rw [Copies.ι_map]
    rfl

/-- The sum of the maps of matching schemes induced by the inclusions is an isomorphism. -/
instance isIso_matchCopies (U : EtaleDiagram X (belowDegree n)) (B : Type u) :
    IsIso (Copies.desc (fun b : B => (U.inclusion b).matchingMap)) :=
  Copies.isIso_desc_of_cartesian (p := U.matchingπ) (q := (U.copies B).matchingπ)
    (fun b => (U.inclusion b).isPullback_matching fun m hm => Copies.isPullback_ι (U.π m hm) b)

/-- Matching schemes commute with the simultaneous disjoint union. -/
def copiesMatchingIso (U : EtaleDiagram X (belowDegree n)) (B : Type u) :
    Copies U.matching B ≅ (U.copies B).matching :=
  asIso (Copies.desc fun b : B => (U.inclusion b).matchingMap)

@[reassoc (attr := simp)]
theorem ι_copiesMatchingIso_hom (U : EtaleDiagram X (belowDegree n)) (b : B) :
    Copies.ι U.matching b ≫ (U.copiesMatchingIso B).hom = (U.inclusion b).matchingMap :=
  Sigma.ι_comp_desc _ _

end EtaleDiagram

end EtaleHomotopy
