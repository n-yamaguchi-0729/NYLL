/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Attachment

/-!
# Constructing a neighborhood deformation from paths

For a closed embedding, the endpoint of a continuous family of paths
contained in its image automatically lifts continuously. Thus a
deformation can be constructed entirely in the ambient neighborhood.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology

universe u

namespace EtaleHomotopy.NeighborhoodDeformation

open Excision

variable {A B : TopCat.{u}} {t : A ⟶ B}

/-- A deformation of a neighborhood onto the image of a closed embedding
lifts to a strong deformation retraction onto the domain of the embedding. -/
def ofPaths (ht : IsClosedEmbedding t) (U : Set B) (ho : IsOpen U) (hu : Set.range t ⊆ U)
    (H : C(U, C(unitInterval, U))) (h₀ : ∀ x, (H x 0).val ∈ Set.range t)
    (h₁ : ∀ x, H x 1 = x) (hfix : ∀ x : U, x.val ∈ Set.range t → ∀ s, H x s = x) :
    NeighborhoodDeformation t := by
  let p : U → A := fun x ↦ (h₀ x).choose
  have hp (x : U) : t (p x) = (H x 0).val := (h₀ x).choose_spec
  have hc : Continuous p := by
    apply ht.isEmbedding.continuous_iff.mpr
    rw [show t ∘ p = _ from funext hp]
    exact continuous_subtypeVal.comp ((continuous_eval_const 0).comp H.continuous)
  refine ⟨ht, U, ho, hu, TopCat.ofHom ⟨p, hc⟩, ?_, TopCat.ofHom H, ?_, h₁, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun a ↦ ht.injective ?_
    change t (p (Space.into t hu a)) = t a
    rw [hp, hfix _ ⟨a, rfl⟩]
    rfl
  · exact fun x ↦ Subtype.ext (hp x).symm
  · exact fun a s ↦ hfix _ ⟨a, rfl⟩ s

end EtaleHomotopy.NeighborhoodDeformation
