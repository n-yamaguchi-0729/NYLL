/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Etale.GlobalSheet
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.OpenClosedSequence

/-!
# A comparison with the presheaf of sheets

On the small étale site of a splitting cover, the sections of a
representable finite étale sheaf are locally the sheets. On a connected
object every section comes from a single sheet.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.EtaleCohomology

universe u

namespace Stacks.Etale.IsSplitOver

variable {X U : Scheme.{u}} {V : X.Etale} {a : U ⟶ X} [Etale a]
  (s : IsSplitOver V.hom a)

/-- Precompose a sheet with the structure map of an object of the site. -/
def sheetHom (W : U.Etale) (i : s.I) : (Scheme.Etale.smallEtaleCompose a).obj W ⟶ V :=
  MorphismProperty.Over.homMk (W.hom ≫ s.sheet i)
    ((Category.assoc _ _ _).trans (congrArg (W.hom ≫ ·) (s.sheet_comp i)))

/-- Send a sheet to the corresponding point of the representable sheaf. -/
def sheetMap :
    (Functor.const U.Etaleᵒᵖ).obj (ULift.{u + 1} s.I) ⟶
      (Scheme.Etale.smallEtaleCompose a).op ⋙
        uliftYoneda.{u + 1}.obj V where
  app W := TypeCat.ofHom fun i ↦ ULift.up (s.sheetHom W.unop i.down)
  naturality W W' f := by
    ext i
    refine ULift.ext (MorphismProperty.Over.Hom.ext ?_)
    change W'.unop.hom ≫ s.sheet i.down = f.unop.left ≫ W.unop.hom ≫ s.sheet i.down
    exact (congrArg (· ≫ s.sheet i.down) (MorphismProperty.Over.w f.unop).symm).trans
      (Category.assoc _ _ _)

/-- Distinct sheets can coincide only over the empty object. -/
instance isLocallyInjective_sheetMap :
    Presheaf.IsLocallyInjective U.smallEtaleTopology s.sheetMap where
  equalizerSieve_mem {Z} x y hxy := by
    by_cases hij : x.down = y.down
    · rw [show x = y from ULift.ext hij, Presheaf.equalizerSieve_self_eq_top]
      exact U.smallEtaleTopology.top_mem _
    · have h : Z.unop.hom ≫ s.sheet x.down = Z.unop.hom ≫ s.sheet y.down :=
        congrArg (fun v : ULift.{u + 1} ((Scheme.Etale.smallEtaleCompose a).obj Z.unop ⟶ V) ↦
          v.down.left) hxy
      exact U.smallEtaleTopology.superset_covering bot_le
        (bot_mem_smallEtaleTopology_of_isEmpty _ (s.isEmpty_of_sheet_eq Z.unop.hom hij h))

/-- Every point is locally one of the sheets on a Zariski cover. -/
instance isLocallySurjective_sheetMap :
    Presheaf.IsLocallySurjective U.smallEtaleTopology s.sheetMap where
  imageSieve_mem {Z} b := by
    obtain ⟨κ, Y, p, hp, idx, hcov, hfac⟩ :=
      s.exists_openCover Z.hom b.down.left (MorphismProperty.Over.w b.down)
    let W : κ → U.Etale := fun k ↦ MorphismProperty.Over.mk ⊤ (p k ≫ Z.hom) inferInstance
    let g : ∀ k, W k ⟶ Z := fun k ↦ MorphismProperty.Over.homMk (p k) rfl
    refine U.smallEtaleTopology.superset_covering ?_
      ((Scheme.ofArrows_mem_smallEtaleTopology_iff g).mpr
        (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (hcov x)))
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro T f ⟨k⟩
    refine ⟨ULift.up (idx k), ULift.ext (MorphismProperty.Over.Hom.ext ?_)⟩
    exact (Category.assoc _ _ _).trans (hfac k).symm

/-- Over a connected object every section is a sheet, globally. -/
theorem surjective_sheetMap_app [IsFinite V.hom] (W : U.Etale) [ConnectedSpace W.left] :
    Function.Surjective (s.sheetMap.app (op W)) := by
  intro b
  obtain ⟨i, hi⟩ :=
    s.exists_eq_sheet (Z := W.left) W.hom b.down.left (MorphismProperty.Over.w b.down)
  exact ⟨ULift.up i, ULift.ext (MorphismProperty.Over.Hom.ext hi)⟩

end Stacks.Etale.IsSplitOver
