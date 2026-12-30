/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Labels
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import StacksFrontier.AlgebraicGeometry.Limits.SeparatedCoproduct

/-!
# Geometry of a trivial discrete bundle

The fold map from arbitrarily many copies is separated, étale and
locally quasi-finite. In particular it satisfies the hypotheses of
effective descent in Stacks 02W8 even for an infinite group.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.Copies

open Labels

variable {S T U : Scheme.{u}} {B : Type u}

theorem pull_repeatMap_label (f : U ⟶ S) (B : Type u) :
    pull (repeatMap B f) (label S B) = label U B := by
  ext z
  obtain ⟨⟨b, x⟩, rfl⟩ := (sigmaMk (fun _ : B => U)).surjective z
  rw [sigmaMk_mk]
  change label S B ((ι U b ≫ repeatMap B f) x) = label U B (ι U b x)
  rw [repeatMap, ι_map, Scheme.Hom.comp_apply, label_ι, label_ι]
  rfl

theorem into_repeatMap (x : T ⟶ U) (a : Labels T B) (f : U ⟶ S) :
    into x a ≫ repeatMap B f = into (x ≫ f) a := by
  apply into_ext
  · rw [Category.assoc, repeatMap, map_fold, into_fold_assoc, into_fold]
  · rw [pull_comp, pull_repeatMap_label, pull_label_into, pull_label_into]

/-- Adding a discrete label commutes with arbitrary base change. -/
theorem isPullback_fold (f : U ⟶ S) (B : Type u) :
    IsPullback (fold U B) (repeatMap B f) f (fold S B) := by
  refine IsPullback.mk' (map_fold f id).symm ?_ ?_
  · intro T x y h k
    apply into_ext h
    rw [← pull_repeatMap_label f B, ← pull_comp, ← pull_comp, k]
  · intro T x y h
    refine ⟨into x (pull y (label S B)), into_fold _ _, ?_⟩
    rw [into_repeatMap, h, into_fold_label]

instance (S : Scheme.{u}) (B : Type u) : Etale (fold S B) :=
  IsZariskiLocalAtSource.sigmaDesc
    (P := show MorphismProperty Scheme.{u} from @Etale) (fun _ => inferInstance)

instance (S : Scheme.{u}) (B : Type u) : LocallyQuasiFinite (fold S B) :=
  IsZariskiLocalAtSource.sigmaDesc
    (P := show MorphismProperty Scheme.{u} from @LocallyQuasiFinite) (fun _ => inferInstance)

instance (S : Scheme.{u}) (B : Type u) : IsSeparated (fold S B) := by
  let X := ⊤_ Scheme.{u}
  have : (Copies X B).IsSeparated :=
    Scheme.isSeparated_sigma (fun _ : B => X) (fun _ => inferInstance)
  have : IsSeparated (fold X B) := by
    rw [terminalIsTerminal.hom_ext (fold X B) (terminal.from _)]
    infer_instance
  rw [← (isPullback_fold (terminal.from S) B).isoPullback_hom_fst]
  infer_instance

end EtaleHomotopy.Copies
