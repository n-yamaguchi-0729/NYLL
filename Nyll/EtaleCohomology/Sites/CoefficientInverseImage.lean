/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Sites.ConstantCoefficientComparison
public import Nyll.EtaleCohomology.Sites.ConstantPullback

/-!
# Inverse image and change of coefficients on constant sheaves

The natural comparison is the mate of the square of direct images with
coefficient change. On a constant sheaf, the universal section at a terminal
object determines the comparison, so it is an isomorphism even if the
coefficient functor is not known to preserve arbitrary colimits.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace EtaleCohomology.Sites

variable {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K] (V : A ⥤ B) [J.HasSheafCompose V] [K.HasSheafCompose V]
    {L : Sheaf J A ⥤ Sheaf K A} {L' : Sheaf J B ⥤ Sheaf K B}
    (adj : L ⊣ F.sheafPushforwardContinuous A J K)
    (adj' : L' ⊣ F.sheafPushforwardContinuous B J K)

/-- The comparison from inverse image after changing coefficients to
changing coefficients after inverse image. -/
def coefficientInverseImageComparison :
    sheafCompose J V ⋙ L' ⟶ L ⋙ sheafCompose K V where
  app X := (adj'.homEquiv _ _).symm ((sheafCompose J V).map (adj.unit.app X))
  naturality X Y f := by
    let R := F.sheafPushforwardContinuous B J K
    let t (Z : Sheaf J A) : (sheafCompose J V).obj Z ⟶
        R.obj ((sheafCompose K V).obj (L.obj Z)) := (sheafCompose J V).map (adj.unit.app Z)
    have h : (sheafCompose J V).map f ≫ t Y =
        t X ≫ R.map ((sheafCompose K V).map (L.map f)) := by
      have h' := congrArg (sheafCompose J V).map (adj.unit.naturality f)
      rw [Functor.map_comp, Functor.map_comp] at h'
      exact h'
    exact (adj'.homEquiv_naturality_left_symm ((sheafCompose J V).map f) (t Y)).symm.trans
      ((congrArg (adj'.homEquiv _ _).symm h).trans
        (adj'.homEquiv_naturality_right_symm (t X) ((sheafCompose K V).map (L.map f))))

variable [HasWeakSheafify J A] [HasWeakSheafify K A]
    [HasWeakSheafify J B] [HasWeakSheafify K B]
    [J.PreservesSheafification V] [K.PreservesSheafification V]
    {T : C} (hT : IsTerminal T) (hFT : IsTerminal (F.obj T))

private theorem constant_unit (M : A) :
    (constantSheafAdj J A hT).unit.app M ≫
      (adj.homEquiv _ _ ((constantSheafCompLeftAdjointIso F A hT hFT L adj).hom.app M)).hom.app
        (op T) = (constantSheafAdj K A hFT).unit.app M := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app ((constantSheafAdj J A hT).comp adj)
    (constantSheafAdj K A hFT) M
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit] at h
  exact h

/-- Compatibility with constant sheaf comparisons, in both coefficient
categories, without a preservation hypothesis on all colimits of the site. -/
theorem coefficientInverseImageComparison_constant (M : A) :
    (coefficientInverseImageComparison F V adj adj').app ((constantSheaf J A).obj M) ≫
      (sheafCompose K V).map ((constantSheafCompLeftAdjointIso F A hT hFT L adj).hom.app M) ≫
      (constantCommuteCompose K V).hom.app M =
    L'.map ((constantCommuteCompose J V).hom.app M) ≫
      (constantSheafCompLeftAdjointIso F B hT hFT L' adj').hom.app (V.obj M) := by
  let X := (constantSheaf J A).obj M
  let Y := (constantSheaf K A).obj M
  let X' := (constantSheaf J B).obj (V.obj M)
  let Y' := (constantSheaf K B).obj (V.obj M)
  let e : (sheafCompose J V).obj X ≅ X' := (constantCommuteCompose J V).app M
  let d : (sheafCompose K V).obj Y ≅ Y' := (constantCommuteCompose K V).app M
  let R := F.sheafPushforwardContinuous B J K
  let u : L.obj X ⟶ Y := (constantSheafCompLeftAdjointIso F A hT hFT L adj).hom.app M
  let u' : L'.obj X' ⟶ Y' := (constantSheafCompLeftAdjointIso F B hT hFT L' adj').hom.app (V.obj M)
  let v := adj.homEquiv X Y u
  let v' := adj'.homEquiv X' Y' u'
  have hv : e.inv ≫ (sheafCompose J V).map v ≫ R.map d.hom = v' := by
    apply ((constantSheafAdj J B hT).homEquiv (V.obj M) (R.obj Y')).injective
    let eT := ((sheafSections J B).obj (op T)).mapIso e
    let dT := ((sheafSections K B).obj (op (F.obj T))).mapIso d
    let η := (constantSheafAdj J A hT).unit.app M
    let η' := (constantSheafAdj J B hT).unit.app (V.obj M)
    have hη : η' ≫ eT.inv = V.map η := by
      have h : V.map η ≫ eT.hom = η' := constantCommuteCompose_unit J V hT M
      erw [← h, Category.assoc, eT.hom_inv_id, Category.comp_id]
    change η' ≫ eT.inv ≫ V.map (v.hom.app (op T)) ≫ dT.hom = η' ≫ v'.hom.app (op T)
    erw [← Category.assoc, hη, ← Category.assoc, ← Functor.map_comp]
    have h : η ≫ v.hom.app (op T) = (constantSheafAdj K A hFT).unit.app M :=
      constant_unit F adj hT hFT M
    rw [h]
    exact (constantCommuteCompose_unit K V hFT M).trans (constant_unit F adj' hT hFT (V.obj M)).symm
  apply (adj'.homEquiv ((sheafCompose J V).obj X) Y').injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  change adj'.homEquiv _ _ ((adj'.homEquiv _ _).symm ((sheafCompose J V).map (adj.unit.app X))) ≫
      R.map ((sheafCompose K V).map u ≫ d.hom) = e.hom ≫ v'
  erw [Equiv.apply_symm_apply]
  rw [R.map_comp, ← hv, e.hom_inv_id_assoc]
  erw [← Category.assoc]
  have h := (sheafCompose J V).map_comp (adj.unit.app X)
    ((F.sheafPushforwardContinuous A J K).map u)
  exact congrArg (fun z => z ≫ R.map d.hom) h.symm

include hT hFT in
/-- The comparison on constant sheaves is invertible. -/
theorem isIso_coefficientInverseImageComparison_constant (M : A) :
    IsIso ((coefficientInverseImageComparison F V adj adj').app ((constantSheaf J A).obj M)) := by
  let g := (sheafCompose K V).map ((constantSheafCompLeftAdjointIso F A hT hFT L adj).hom.app M) ≫
      (constantCommuteCompose K V).hom.app M
  have : IsIso ((coefficientInverseImageComparison F V adj adj').app
      ((constantSheaf J A).obj M) ≫ g) := by
    dsimp only [g]
    rw [coefficientInverseImageComparison_constant]
    infer_instance
  exact IsIso.of_isIso_comp_right _ g

end EtaleCohomology.Sites
