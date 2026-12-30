/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.KPiOne.SplitSections
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.AbelianUnderlyingSets
import Nyll.SchemeTheory.Etale.ConnectedSplitting
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.MainstreamRepresentability
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ConstantSheafInverseImage

/-!
# Trivializing finite locally constant abelian sheaves

Represent the underlying sheaf of sets by a finite étale scheme. After a
connected finite étale splitting cover the sheets give a locally bijective
comparison which is surjective on global sections. Its image is therefore
a finite group and the comparison yields an isomorphism of abelian sheaves.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.EtaleCohomology

universe u

namespace AlgebraicGeometry.EtaleKPiOne

variable {X U : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})

private lemma constant_on_splitting_cover {V : X.Etale} [IsFinite V.hom]
    (e : (sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj F ≅
      X.smallEtaleTopology.uliftYoneda.{u + 1}.obj V)
    [ConnectedSpace U] (a : U ⟶ X) [Etale a] (s : Stacks.Etale.IsSplitOver V.hom a) :
    ∃ M : AddCommGrpCat.{u + 1}, Finite M ∧
      Nonempty ((etaleAbelianInverseImage.{u, 0} a).obj F ≅
        (constantSheaf U.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M) := by
  let G := (etaleRestriction.{u, 0} a).obj F
  let e' : (Scheme.Etale.smallEtaleCompose a).op ⋙ uliftYoneda.{u + 1}.obj V ≅
      G.obj ⋙ forget AddCommGrpCat :=
    Functor.isoWhiskerLeft (Scheme.Etale.smallEtaleCompose a).op
      ((sheafToPresheaf _ _).mapIso e.symm)
  let η := s.sheetMap ≫ e'.hom
  have : Finite s.I := s.finite_I
  have : ConnectedSpace (etaleSiteTerminal U).left := ‹ConnectedSpace U›
  have h : Function.Surjective (η.app (op (etaleSiteTerminal U))) :=
    (ConcreteCategory.bijective_of_isIso (e'.hom.app _)).surjective.comp
      (s.surjective_sheetMap_app (etaleSiteTerminal U))
  obtain ⟨M, hM, ⟨eM⟩⟩ := Stacks.ConstantSheaf.isConstant_of_finite_range
    U.smallEtaleTopology G (ULift.{u + 1} s.I) η inferInstance inferInstance
    (etaleSiteTerminalIsTerminal U) (h 0) (fun _ _ _ _ ↦ h _) (fun _ _ ↦ h _)
  exact ⟨M, hM, ⟨(etaleAbelianInverseImageRestrictionIso.{u, 0} a).app F ≪≫ eM.symm⟩⟩

/-- A finite locally constant abelian sheaf on a connected affine scheme becomes
constant on a connected finite étale surjection. -/
theorem exists_connected_trivialization [IsAffine X] [ConnectedSpace X]
    (hF : Stacks.ConstantSheaf.IsFiniteLocallyConstant X.smallEtaleTopology F) :
    ∃ (U : Scheme.{u}) (a : U ⟶ X), ConnectedSpace U ∧ IsFinite a ∧ Etale a ∧
      Surjective a ∧ ∃ M : AddCommGrpCat.{u + 1}, Finite M ∧
        Nonempty ((etaleAbelianInverseImage.{u, 0} a).obj F ≅
          (constantSheaf U.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M) := by
  have := Stacks.ConstantSheaf.isFiniteLocallyConstant_forget _ F hF
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_isFinite_iso_uliftYoneda_of_isFiniteLocallyConstant
    ((sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj F)
  obtain ⟨U, a, hc, hf, he, hs, ⟨s⟩⟩ :=
    Stacks.Etale.exists_connected_finite_etale_splitting (X := X) (P := V.left) V.hom
  exact ⟨U, a, hc, hf, he, hs, constant_on_splitting_cover F e a s⟩

end AlgebraicGeometry.EtaleKPiOne
