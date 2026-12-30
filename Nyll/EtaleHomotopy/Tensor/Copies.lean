/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.Pieces
public import Nyll.EtaleHomotopy.Components.Basic

/-!
# Disjoint unions of copies of a scheme

Horizontal tensoring by a simplicial set is formed degreewise by this
construction. We keep the summand label explicit to track geometric
points, components and maps between different sets of labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- A disjoint union of identical schemes, one for each label. -/
abbrev Copies (X : Scheme.{u}) (B : Type u) : Scheme.{u} := ∐ fun _ : B => X

namespace Copies

variable {S X Y Z : Scheme.{u}} {B C D : Type u}

/-- Include one copy. -/
abbrev ι (X : Scheme.{u}) (b : B) : X ⟶ Copies X B := Sigma.ι (fun _ : B => X) b

/-- A map out of a disjoint union, specified separately on the copies. -/
abbrev desc (g : B → (X ⟶ Y)) : Copies X B ⟶ Y := Sigma.desc g

/-- Discard the label. -/
def fold (X : Scheme.{u}) (B : Type u) : Copies X B ⟶ X := desc fun _ => 𝟙 X

@[reassoc (attr := simp)]
theorem ι_fold (b : B) : ι X b ≫ fold X B = 𝟙 _ := Sigma.ι_comp_desc _ _

/-- Map both scheme and label. -/
def map (f : X ⟶ Y) (g : B → C) : Copies X B ⟶ Copies Y C :=
  desc fun b => f ≫ ι Y (g b)

@[reassoc (attr := simp)]
theorem ι_map (f : X ⟶ Y) (g : B → C) (b : B) : ι X b ≫ map f g = f ≫ ι Y (g b) :=
  Sigma.ι_comp_desc _ _

theorem hom_ext {f g : Copies X B ⟶ Y} (h : ∀ b, ι X b ≫ f = ι X b ≫ g) : f = g :=
  Sigma.hom_ext _ _ h

@[simp]
theorem map_id (X : Scheme.{u}) (B : Type u) : map (𝟙 X) (id : B → B) = 𝟙 _ := by
  apply hom_ext
  intro b
  rw [ι_map, Category.id_comp, Category.comp_id]
  rfl

theorem map_comp (f : X ⟶ Y) (f' : Y ⟶ Z) (g : B → C) (g' : C → D) :
    map (f ≫ f') (g' ∘ g) = map f g ≫ map f' g' := by
  apply hom_ext
  intro b
  rw [ι_map, ι_map_assoc, ι_map, Category.assoc]
  rfl

@[reassoc (attr := simp)]
theorem map_fold (f : X ⟶ Y) (g : B → C) : map f g ≫ fold Y C = fold X B ≫ f := by
  apply hom_ext
  intro b
  rw [ι_map_assoc, ι_fold, ι_fold_assoc, Category.comp_id]

/-- Apply one scheme map separately to all copies. -/
abbrev repeatMap (B : Type u) (f : X ⟶ Y) := map f (id : B → B)

theorem repeatMap_eq (B : Type u) (f : X ⟶ Y) :
    repeatMap B f = Limits.Sigma.map (fun _ : B => f) := by
  apply hom_ext
  intro b
  rw [repeatMap, ι_map, ι, Sigma.ι_map]
  rfl

theorem isPullback_ι (f : X ⟶ Y) (b : B) :
    IsPullback f (ι X b) (ι Y b) (repeatMap B f) := by
  rw [repeatMap_eq]
  exact Scheme.isPullback_sigmaι_sigmaMap (fun _ : B => f) b

instance (B : Type u) (f : X ⟶ Y) [Etale f] : Etale (repeatMap B f) := by
  rw [repeatMap_eq]
  exact (IsZariskiLocalAtTarget.sigmaMap_iff (fun _ : B => f)
    (show MorphismProperty Scheme.{u} from @Etale)).mpr fun _ => inferInstance

instance (B : Type u) (f : X ⟶ Y) [IsSeparated f] : IsSeparated (repeatMap B f) := by
  rw [repeatMap_eq]
  exact (IsZariskiLocalAtTarget.sigmaMap_iff (fun _ : B => f)
    (show MorphismProperty Scheme.{u} from @IsSeparated)).mpr fun _ => inferInstance

instance (X : Scheme.{u}) (B : Type u) [IsLocallyNoetherian X] :
    IsLocallyNoetherian (Copies X B) :=
  (isLocallyNoetherian_iff_openCover (sigmaOpenCover (fun _ : B => X))).mpr fun _ =>
    inferInstanceAs (IsLocallyNoetherian X)

theorem covers {P : PointFamily.{u}} (h : P.Covers X) (B : Type u) :
    P.Covers (Copies X B) := by
  intro z
  obtain ⟨⟨b, x⟩, rfl⟩ := (sigmaMk (fun _ : B => X)).surjective z
  rw [sigmaMk_mk]
  obtain ⟨p, rfl⟩ := h x
  exact ⟨P.map (ι X b) p, rfl⟩

end Copies

end EtaleHomotopy
