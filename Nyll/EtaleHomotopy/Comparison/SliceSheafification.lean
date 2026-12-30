/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.SliceConstant
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Constant sections after change of site

A local equivalence on a slice specified by a section transports to
the new slice by the inverse image of sheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace EtaleHomotopy.SliceNeighborhood

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Restriction to a slice preserves local equivalences. -/
theorem W_over (W : C) [HasWeakSheafify J A] [HasWeakSheafify (J.over W) A]
    [∀ G : (Over W)ᵒᵖ ⥤ A, (Over.forget W).op.HasPointwiseRightKanExtension G]
    {H G : Cᵒᵖ ⥤ A} {f : H ⟶ G} (hf : J.W f) :
    (J.over W).W (Functor.whiskerLeft (Over.forget W).op f) := by
  rw [J.W_iff] at hf
  rw [(J.over W).W_iff]
  let e := (Over.forget W).pushforwardContinuousSheafificationCompatibility A (J.over W) J
  have : IsIso ((presheafToSheaf (J.over W) A).map
      (Functor.whiskerLeft (Over.forget W).op f) ≫ (e.app G).hom) := by
    erw [e.hom.naturality f]
    rw [Functor.comp_map]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (e.app G).hom

variable {W : C} {B : A} {H : Cᵒᵖ ⥤ A}

/-- The constant-presheaf arrow on a slice associated to a section. -/
def sectionCone (p : B ⟶ H.obj (op W)) :
    (Functor.const (Over W)ᵒᵖ).obj B ⟶ (Over.forget W).op ⋙ H where
  app V := p ≫ H.map V.unop.hom.op
  naturality V T i := by
    change 𝟙 B ≫ p ≫ H.map T.unop.hom.op =
      (p ≫ H.map V.unop.hom.op) ≫ H.map i.unop.left.op
    rw [Category.id_comp, Category.assoc, ← H.map_comp, ← op_comp]
    exact congrArg (fun g ↦ p ≫ H.map g.op) (Over.w i.unop).symm

variable (F : C ⥤ D) [RepresentablyFlat F] [F.IsContinuous J K]
  [F.op.HasPointwiseLeftKanExtension H] (p : B ⟶ H.obj (op W))

/-- Extension of a trivializing section by left Kan extension. -/
theorem W_sectionCone_kan (hp : (J.over W).W (sectionCone p)) :
    (K.over (F.obj W)).W (sectionCone (H := F.op.leftKanExtension H)
      (p ≫ (F.op.leftKanExtensionUnit H).app (op W))) := by
  have := flat F W
  have := continuous F W (J := J) (K := K)
  have := isLeftKanExtension F W H
  refine W_const_of_kan (Over.post F) (sliceUnit F W H) _ _ hp ?_
  refine NatTrans.ext (funext fun V ↦ ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (p ≫ ·)
    ((F.op.leftKanExtensionUnit H).naturality V.unop.hom.op).symm).trans
      (Category.assoc _ _ _).symm)

variable [HasWeakSheafify K A]

/-- The presheaf map inducing inverse image, before restricting to the slice. -/
def pullUnit (H : Cᵒᵖ ⥤ A) [F.op.HasPointwiseLeftKanExtension H] :
    H ⟶ F.op ⋙ sheafify K (F.op.leftKanExtension H) :=
  F.op.leftKanExtensionUnit H ≫ Functor.whiskerLeft F.op (toSheafify K _)

/-- The image of a trivializing section still trivializes on the new slice. -/
theorem W_sectionCone_pull [HasWeakSheafify (K.over (F.obj W)) A]
    [∀ G : (Over (F.obj W))ᵒᵖ ⥤ A,
      (Over.forget (F.obj W)).op.HasPointwiseRightKanExtension G]
    (hp : (J.over W).W (sectionCone p)) :
    (K.over (F.obj W)).W (sectionCone (H := sheafify K (F.op.leftKanExtension H))
      (p ≫ (pullUnit (K := K) F H).app (op W))) := by
  have h := W_sectionCone_kan F (K := K) p hp
  have h' := W_over (F.obj W) (K.W_toSheafify (F.op.leftKanExtension H))
  convert (K.over (F.obj W)).W.comp_mem _ _ h h' using 1
  symm
  refine NatTrans.ext (funext fun V ↦ ?_)
  dsimp only [sectionCone, NatTrans.comp_app, Functor.whiskerLeft_app, pullUnit]
  erw [Category.assoc, (toSheafify K (F.op.leftKanExtension H)).naturality V.unop.hom.op]
  simp only [Category.assoc, Functor.op_obj]

end EtaleHomotopy.SliceNeighborhood
