/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeStage

/-!
# Naturality of the comparison between local and étale cohomology

Pull back the chosen presentation of a locally constant abelian sheaf
and pass to a common refinement with the chosen presentation on the
source. This gives a map of cohomology functors compatible with étale
pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} {X Y : P.Base}
  [(components.obj X.obj).IsConnected] [(components.obj Y.obj).IsConnected]
  (f : Y ⟶ X) (n : ℕ)

namespace Comparison

variable (F : LocallyConstantAbelianSheaf X)

/-- Pullback on cohomology represented in the chosen presentations. -/
def localCoefficientPullback :
    (presentation X F).localGroup n ⟶
      (presentation Y ((locallyConstantInverseImage f).obj F)).localGroup n :=
  let e := presentation X F
  let d := presentation Y ((locallyConstantInverseImage f).obj F)
  e.localGroupPull f n ≫ (e.pullAbelianFrame f).changeOver d n
    (IsCofiltered.minToLeft _ _) (IsCofiltered.minToRight _ _) (𝟙 _)

@[reassoc]
theorem localCoefficientPullback_comparison :
    localCoefficientPullback f n F ≫
        ((presentation Y ((locallyConstantInverseImage f).obj F)).comparison n).hom =
      ((presentation X F).comparison n).hom ≫ (cohomologyPullback f.hom n).app F.obj := by
  let e := presentation X F
  let d : StageFrame Y ((inverseImage f.hom).obj F.obj) :=
    presentation Y ((locallyConstantInverseImage f).obj F)
  have h := (e.pullAbelianFrame f).changeOver_comparison d n
    (IsCofiltered.minToLeft _ _) (IsCofiltered.minToRight _ _) (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact (Category.assoc _ _ _).trans
    ((congrArg (e.localGroupPull f n ≫ ·) h).trans (e.localGroupPull_comparison f n))

private theorem square_natural {C : Type*} [Category* C]
    {A B D E A' B' D' E' : C}
    {w : A ⟶ B} {x : B ⟶ E} {y : A ⟶ D} {z : D ⟶ E}
    {w' : A' ⟶ B'} {x' : B' ⟶ E'} {y' : A' ⟶ D'} {z' : D' ⟶ E'}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'} {e : E ≅ E'}
    (hw : w ≫ b = a ≫ w') (hx : x ≫ e.hom = b ≫ x')
    (hy : y ≫ d = a ≫ y') (hz : z ≫ e.hom = d ≫ z')
    (q : w' ≫ x' = y' ≫ z') : w ≫ x = y ≫ z := by
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, hx, ← Category.assoc, hw, Category.assoc, q, Category.assoc y,
    hz, ← Category.assoc y, hy, Category.assoc]

end Comparison

open Comparison

/-- The morphism of étale types acts on continuous cohomology with
locally constant abelian coefficients, naturally in the sheaf. -/
def localCohomologyViaTypePullback :
    localCohomologyViaType X n ⟶ locallyConstantInverseImage f ⋙ localCohomologyViaType Y n where
  app F := localCoefficientPullback f n F
  naturality F G a := by
    exact Comparison.square_natural
      (e := (presentation Y ((locallyConstantInverseImage f).obj G)).comparison n)
      (localCoefficientMap_comparison X n a)
      (localCoefficientPullback_comparison f n G) (localCoefficientPullback_comparison f n F)
      (localCoefficientMap_comparison Y n ((locallyConstantInverseImage f).map a))
      ((cohomologyPullback f.hom n).naturality a.hom)

/-- The comparison isomorphism for all locally constant abelian
sheaves commutes with inverse image under a morphism of bases. -/
theorem etaleTypeLocalCohomologyNatIso_baseChange :
    (etaleTypeLocalCohomologyNatIso X n).hom ≫ localCohomologyViaTypePullback f n =
      Functor.whiskerLeft (locallyConstantAbelian X).ι (cohomologyPullback f.hom n) ≫
        Functor.whiskerLeft (locallyConstantInverseImage f)
          (etaleTypeLocalCohomologyNatIso Y n).hom := by
  refine NatTrans.ext (funext fun F ↦ ?_)
  let a := (presentation X F).comparison n
  let b := (presentation Y ((locallyConstantInverseImage f).obj F)).comparison n
  change a.inv ≫ localCoefficientPullback f n F = (cohomologyPullback f.hom n).app F.obj ≫ b.inv
  exact (Iso.eq_comp_inv b).mpr (by
    rw [Category.assoc, localCoefficientPullback_comparison]
    exact a.inv_hom_id_assoc _)

end EtaleHomotopy
