/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Matching
public import Nyll.EtaleHomotopy.Hypercover.MatchingMap

/-!
# Open subdiagrams of an étale diagram

A family of opens stable under the simplex operators defines an
étale diagram. Natural transformations preserving these opens
restrict, and the induced inclusion on matching schemes is a
monomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram

variable {X Y : Scheme.{u}} {I : ℕ → Prop}

/-- A family of opens stable under the operators of a diagram. -/
structure OpenPart (U : EtaleDiagram X I) where
  /-- The chosen open in each degree. -/
  part (n : ℕ) (hn : I n) : (U.obj n hn).Opens
  /-- The operators of the original diagram restrict to the opens. -/
  stable {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : I m) (hn : I n) :
    part n hn ≤ U.map a hm hn ⁻¹ᵁ part m hm

namespace OpenPart

variable {U : EtaleDiagram X I} {V : EtaleDiagram Y I} (A : U.OpenPart)

/-- Restrict the augmentation and all simplicial operators to the chosen opens. -/
def diagram : EtaleDiagram X I where
  obj n hn := (A.part n hn).toScheme
  π n hn := (A.part n hn).ι ≫ U.π n hn
  etale _ _ := inferInstance
  map a hm hn := (U.map a hm hn).resLE _ _ (A.stable a hm hn)
  map_π a hm hn := by
    rw [Scheme.Hom.resLE_comp_ι_assoc, U.map_π]
  map_id n hn := by
    rw [← cancel_mono (A.part n hn).ι, Scheme.Hom.resLE_comp_ι, U.map_id, Category.comp_id,
      Category.id_comp]
  map_comp a b hl hm hn := by
    rw [← cancel_mono (A.part _ hl).ι, Scheme.Hom.resLE_comp_ι, U.map_comp a b hl hm hn,
      Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc]

/-- The natural inclusion of the open subdiagram. -/
def inclusion : A.diagram.Hom U (𝟙 X) where
  app n hn := (A.part n hn).ι
  w _ _ := (Category.comp_id _).symm
  naturality a hm hn := Scheme.Hom.resLE_comp_ι _ (A.stable a hm hn)

/-- Morphisms preserving the chosen opens restrict to the open subdiagrams. -/
def restrictHom (B : V.OpenPart) {f : X ⟶ Y} (φ : U.Hom V f)
    (h : ∀ n (hn : I n), A.part n hn ≤ φ.app n hn ⁻¹ᵁ B.part n hn) :
    A.diagram.Hom B.diagram f where
  app n hn := (φ.app n hn).resLE _ _ (h n hn)
  w n hn := by
    change _ ≫ (B.part n hn).ι ≫ V.π n hn = ((A.part n hn).ι ≫ U.π n hn) ≫ f
    erw [Scheme.Hom.resLE_comp_ι_assoc, φ.w, Category.assoc]
  naturality {m n} a hm hn := by
    change (U.map a hm hn).resLE _ _ (A.stable a hm hn) ≫
      (φ.app m hm).resLE _ _ (h m hm) = (φ.app n hn).resLE _ _ (h n hn) ≫
      (V.map a hm hn).resLE _ _ (B.stable a hm hn)
    rw [← cancel_mono (B.part m hm).ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.resLE_comp_ι_assoc, φ.naturality, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.resLE_comp_ι_assoc]

end OpenPart

/-- A levelwise monomorphism over the identity induces a monomorphism on matching schemes. -/
theorem Hom.mono_matchingMap {n : ℕ} {U V : EtaleDiagram X (belowDegree n)}
    (φ : U.Hom V (𝟙 X)) (h : ∀ m (hm : m < n), Mono (φ.app m hm)) :
    Mono φ.matchingMap := by
  constructor
  intro T f g he
  refine matching_ext ?_ fun {m} a hm => ?_
  · have hw := congrArg (· ≫ V.matchingπ) he
    rwa [Category.assoc, Category.assoc, φ.matchingMap_π, Category.comp_id] at hw
  · have hw := congrArg (· ≫ V.face a hm) he
    rw [Category.assoc, Category.assoc, φ.matchingMap_face,
      ← Category.assoc, ← Category.assoc] at hw
    exact (cancel_mono (φ.app m hm)).mp hw

end EtaleHomotopy.EtaleDiagram
