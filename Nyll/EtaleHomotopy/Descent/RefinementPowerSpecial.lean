/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.PowerDiagram
public import Nyll.EtaleHomotopy.Hypercover.Special

/-!
# Special maps are preserved by finite products of base changes

A relative boundary in a finite product has a relative boundary in
each factor. Lift in all factors separately and use the common base
map to reassemble the lifted simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Power

open EtaleDiagram

variable {X Y : Scheme.{u}} {J : Type} [Finite J] (f : J → (X ⟶ Y))
  {U V : Hypercover Y} (φ : U.Hom V (𝟙 Y))
  (ψ : (diagram f U).Hom (diagram f V) (𝟙 X))
  (hψ : ∀ (j : J) (n : ℕ), ψ.app n trivial ≫ (projection f V j).app n trivial =
    (projection f U j).app n trivial ≫ φ.app n trivial)

include hψ in
/-- Commutativity of the squares on matching objects. -/
theorem matching_projection (j : J) (n : ℕ) :
    (ψ.prior n trivial).matchingMap ≫ ((projection f V j).prior n trivial).matchingMap =
      ((projection f U j).prior n trivial).matchingMap ≫ (φ.prior n trivial).matchingMap := by
  apply matching_ext
  · rw [Category.assoc, Hom.matchingMap_π, Hom.matchingMap_π_assoc, Category.id_comp,
      Category.assoc, Hom.matchingMap_π, Category.comp_id, Hom.matchingMap_π]
  intro m a hm
  rw [Category.assoc, Hom.matchingMap_face, Hom.matchingMap_face_assoc,
      Category.assoc _ _ ((V.prior n trivial).face a hm),
      Hom.matchingMap_face, Hom.matchingMap_face_assoc]
  exact congrArg (_ ≫ ·) (hψ j m)

include hψ in
/-- A map acting by a given special map in every factor is special. -/
theorem isSpecial_of_projections (hφ : φ.IsSpecial) : ψ.IsSpecial := by
  apply EtaleDiagram.Hom.isSpecial_of_lift
  intro P i n hn b y e
  have hj (j : J) :
      (b ≫ ((projection f U j).prior n trivial).matchingMap) ≫
        (φ.prior n trivial).matchingMap =
      (y ≫ (projection f V j).app n trivial) ≫ V.comparison n trivial := by
    rw [Category.assoc, ← matching_projection f φ ψ hψ j n, ← Category.assoc, e,
      Category.assoc, ← Hom.comparison_naturality, Category.assoc]
  choose z hz hφz using fun j ↦ hφ.exists_lift _ _ (hj j)
  let p := b ≫ ((diagram f U).prior n trivial).matchingπ
  have hp (j : J) : z j ≫ U.π n trivial = p ≫ f j := by
    rw [← U.comparison_π, ← Category.assoc, hz, Category.assoc,
      Hom.matchingMap_π, ← Category.assoc]
  let t : P.spec i ⟶ (diagram f U).obj n trivial := lift f (U.π n trivial) p z hp
  have ht : t ≫ (diagram f U).π n trivial = p := lift_π _ _ _ _ _
  have htz (j : J) : t ≫ (projection f U j).app n trivial = z j :=
    lift_proj f (U.π n trivial) p z hp j
  refine ⟨t, matching_ext ?_ ?_, diagram_ext f V ?_ ?_⟩
  · rw [Category.assoc, comparison_π, ht]
  · intro m a hm
    rw [Category.assoc, comparison_face]
    apply diagram_ext f U
    · have h : (t ≫ (diagram f U).map a trivial trivial) ≫ (diagram f U).π m trivial = p := by
        rw [Category.assoc, map_π, ht]
      exact h.trans ((Category.assoc b _ _).trans (congrArg (b ≫ ·)
        (((diagram f U).prior n trivial).face_π a hm))).symm
    intro j
    have hj' := congrArg (· ≫ (U.prior n trivial).face a hm) (hz j)
    rw [Category.assoc, comparison_face, Category.assoc, Hom.matchingMap_face,
      ← Category.assoc] at hj'
    have h : (t ≫ (diagram f U).map a trivial trivial) ≫ (projection f U j).app m trivial =
        z j ≫ U.map a trivial trivial := by
      rw [Category.assoc, Hom.naturality, ← Category.assoc, htz]
    exact h.trans hj'
  · have he := congrArg (· ≫ ((diagram f V).prior n trivial).matchingπ) e
    rw [Category.assoc, Hom.matchingMap_π, Category.comp_id, Category.assoc,
      comparison_π] at he
    rw [Category.assoc, Hom.w, Category.comp_id, ht]
    exact he
  · intro j
    rw [Category.assoc, hψ, ← Category.assoc, htz, hφz]

end EtaleHomotopy.Power
