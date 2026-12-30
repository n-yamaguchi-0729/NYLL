/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Copies

/-!
# Pulling back a decomposition into copies

A family of cartesian squares over the coproduct injections determines a
coproduct decomposition of the top scheme. This will identify matching
schemes without assuming that arbitrary finite limits preserve coproducts.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Copies

variable {X Y T : Scheme.{u}} {B : Type u} {p : X ⟶ Y}
  {q : T ⟶ Copies Y B} {j : B → (X ⟶ T)}

private theorem isOpenImmersion_of_cartesian {b : B}
    (h : IsPullback p (j b) (ι Y b) q) : IsOpenImmersion (j b) := by
  rw [← h.isoPullback_hom_snd]
  infer_instance

private theorem opensRange_of_cartesian {b : B} (h : IsPullback p (j b) (ι Y b) q)
    [IsOpenImmersion (j b)] : (j b).opensRange = q ⁻¹ᵁ (ι Y b).opensRange := by
  rw [← Scheme.Hom.opensRange_pullbackSnd]
  apply TopologicalSpace.Opens.ext
  exact (congrArg (fun (f : X ⟶ T) => Set.range f) h.isoPullback_hom_snd.symm).trans
    (congrArg (fun U : T.Opens => (U : Set T))
      (Scheme.Hom.opensRange_comp_of_isIso h.isoPullback.hom (pullback.snd _ _)))

/-- A decomposition into copies pulls back to the given copies. -/
theorem isIso_desc_of_cartesian (h : ∀ b : B, IsPullback p (j b) (ι Y b) q) :
    IsIso (desc j) := by
  have : ∀ b, IsOpenImmersion (j b) := fun b => isOpenImmersion_of_cartesian (h b)
  obtain ⟨_, hd, ht, _⟩ :=
    Scheme.isClopen_preimage_sigmaInj_and_existsUnique_lift_of_hom_sigma (fun _ : B => Y) q
  have e : ∀ b, (j b).opensRange = q ⁻¹ᵁ (ι Y b).opensRange :=
    fun b => opensRange_of_cartesian (h b)
  have hi : Nonempty (IsColimit (Cofan.mk T j)) := by
    refine nonempty_isColimit_cofanMk_of (X := fun _ : B => X) j ?_ ?_
    · rw [iSup_congr e]
      exact ht
    · intro b c hbc
      change Disjoint (j b).opensRange (j c).opensRange
      rw [e, e]
      exact hd b c hbc
  exact (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk T j)).mp hi

end Copies

end EtaleHomotopy
