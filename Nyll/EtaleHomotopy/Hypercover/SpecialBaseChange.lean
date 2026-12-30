/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Special

/-!
# Base change for special maps

A levelwise pullback square of diagrams over a base map induces a pullback
square on matching objects. In particular special maps of diagrams over a
fixed base remain special after arbitrary base change.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

variable {X Y : Scheme.{u}} {I : ℕ → Prop}
  {T W : EtaleDiagram X I} {U V : EtaleDiagram Y I} {f : X ⟶ Y}

/-- Every morphism of augmented étale diagrams over a fixed base is termwise étale. -/
instance Hom.etale_app (φ : U.Hom V (𝟙 Y)) (n : ℕ) (hn : I n) : Etale (φ.app n hn) := by
  have : Etale (φ.app n hn ≫ V.π n hn) := by
    rw [φ.w, Category.comp_id]
    infer_instance
  exact Etale.of_comp _ (V.π n hn)

section

variable {n : ℕ} {T W : EtaleDiagram X (belowDegree n)}
  {U V : EtaleDiagram Y (belowDegree n)}
  (a : T.Hom W (𝟙 X)) (b : T.Hom U f) (ψ : W.Hom V f) (φ : U.Hom V (𝟙 Y))
  (h : ∀ m hm, IsPullback (a.app m hm) (b.app m hm) (ψ.app m hm) (φ.app m hm))

include h

/-- The matching construction preserves pullbacks of augmented diagrams. -/
theorem isPullback_matchingMap :
    IsPullback a.matchingMap b.matchingMap ψ.matchingMap φ.matchingMap := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply matching_ext
    · simp only [Category.assoc, Hom.matchingMap_π, Hom.matchingMap_π_assoc,
        Category.comp_id, Category.id_comp]
    · intro m i hm
      simp only [Category.assoc, Hom.matchingMap_face, Hom.matchingMap_face_assoc, (h m hm).w]
  · intro S r s ha hb
    apply matching_ext
    · have e := congrArg (· ≫ W.matchingπ) ha
      rwa [Category.assoc, Category.assoc, Hom.matchingMap_π, Category.comp_id] at e
    · intro m i hm
      apply (h m hm).hom_ext
      · have e := congrArg (· ≫ W.face i hm) ha
        rwa [Category.assoc, Category.assoc, Hom.matchingMap_face, ← Category.assoc,
          ← Category.assoc] at e
      · have e := congrArg (· ≫ U.face i hm) hb
        rwa [Category.assoc, Category.assoc, Hom.matchingMap_face, ← Category.assoc,
          ← Category.assoc] at e
  · intro S r s e
    have E (m : ℕ) (i : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) :
        (r ≫ W.face i hm) ≫ ψ.app m hm = (s ≫ U.face i hm) ≫ φ.app m hm := by
      rw [Category.assoc, Category.assoc, ← Hom.matchingMap_face, ← Hom.matchingMap_face,
        ← Category.assoc, e, Category.assoc]
    let d : T.Boundary (r ≫ W.matchingπ) :=
      { app := fun {m} i hm => (h m hm).lift _ _ (E m i hm)
        w := fun {m} i hm => by
          have eq := a.w m hm
          rw [Category.comp_id] at eq
          rw [← eq, ← Category.assoc, IsPullback.lift_fst, Category.assoc, face_π]
        naturality := fun {l m} i j hl hm => by
          apply (h l hl).hom_ext
          · rw [Category.assoc, a.naturality, IsPullback.lift_fst_assoc,
              IsPullback.lift_fst, Category.assoc, face_map]
          · rw [Category.assoc, b.naturality, IsPullback.lift_snd_assoc,
              IsPullback.lift_snd, Category.assoc, face_map] }
    refine ⟨d.lift, ?_, ?_⟩
    · apply matching_ext
      · rw [Category.assoc, Hom.matchingMap_π, Category.comp_id, Boundary.lift_π]
      · intro m i hm
        rw [Category.assoc, Hom.matchingMap_face, Boundary.lift_face_assoc]
        exact (h m hm).lift_fst _ _ _
    · apply matching_ext
      · have e' := congrArg (· ≫ V.matchingπ) e
        rw [Category.assoc, Category.assoc, Hom.matchingMap_π, Hom.matchingMap_π,
          Category.comp_id] at e'
        rw [Category.assoc, Hom.matchingMap_π, Boundary.lift_π_assoc, Category.assoc, e']
      · intro m i hm
        rw [Category.assoc, Hom.matchingMap_face, Boundary.lift_face_assoc]
        exact (h m hm).lift_snd _ _ _

end

/-- A pullback of a special map is special. -/
theorem Hom.IsSpecial.of_isPullback [Downward I] {φ : U.Hom V (𝟙 Y)} (hφ : φ.IsSpecial)
    {a : T.Hom W (𝟙 X)} {b : T.Hom U f} {ψ : W.Hom V f}
    (h : ∀ m hm, IsPullback (a.app m hm) (b.app m hm) (ψ.app m hm) (φ.app m hm)) :
    a.IsSpecial := by
  apply isSpecial_of_lift
  intro P i n hn d w e
  have hp := isPullback_matchingMap (a.prior n hn) (b.prior n hn)
    (ψ.prior n hn) (φ.prior n hn) (fun m hm => h m (Downward.lt hm hn))
  obtain ⟨u, hu, he⟩ := hφ.exists_lift (d ≫ (b.prior n hn).matchingMap) (w ≫ ψ.app n hn)
    (by rw [Category.assoc, ← hp.w, ← Category.assoc, e, Category.assoc,
      Category.assoc, ψ.comparison_naturality])
  refine ⟨(h n hn).lift w u he.symm, hp.hom_ext ?_ ?_, (h n hn).lift_fst _ _ _⟩
  · rw [Category.assoc, ← a.comparison_naturality, IsPullback.lift_fst_assoc, e]
  · rw [Category.assoc, ← b.comparison_naturality, IsPullback.lift_snd_assoc, hu]

end EtaleDiagram

end EtaleHomotopy
