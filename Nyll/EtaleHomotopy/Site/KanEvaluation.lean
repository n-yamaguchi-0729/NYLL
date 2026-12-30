/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ComponentMono
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Pointwise computation of left Kan extension on large categories

The colimit formula will be used when the category of opens is larger
than its hom sets. This is the large-category counterpart to Mathlib's
`lanEvaluationIsoColim`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace EtaleHomotopy

noncomputable section

variable {A : Type*} [Category* A] {B : Type*} [Category* B]
  (L : A ⥤ B) (C : Type*) [Category* C] (U : B)
  [∀ V : B, HasColimitsOfShape (CostructuredArrow L V) C]

/-- Evaluation of left Kan extension is restriction to a comma category
followed by colimit. -/
def lanEvaluationIso :
    L.lan ⋙ (evaluation B C).obj U ≅
      (Functor.whiskeringLeft _ _ C).obj (CostructuredArrow.proj L U) ⋙ colim :=
  NatIso.ofComponents (fun F ↦
    IsColimit.coconePointUniqueUpToIso
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit L F U)
      (colimit.isColimit _)) (fun {F G} f ↦ by
    apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit L F U).hom_ext
    intro V
    have h (H : A ⥤ C) := IsColimit.comp_coconePointUniqueUpToIso_hom
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit L H U) (colimit.isColimit _) V
    have e := NatTrans.congr_app (L.lanUnit.naturality f) V.left
    dsimp at h e ⊢
    simp only [Category.assoc] at h ⊢
    simp only [Functor.lan, Functor.lanUnit] at e ⊢
    erw [Category.assoc, Category.assoc, reassoc_of% h F, NatTrans.naturality_assoc,
      ← reassoc_of% e, h G, ι_colimMap, Functor.whiskerLeft_app]
    rfl)

end

end EtaleHomotopy
