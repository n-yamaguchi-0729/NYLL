/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.EtalePullback
public import Nyll.EtaleHomotopy.Site.ResolutionGenerator
public import Nyll.EtaleHomotopy.Site.RestrictionBaseChange

/-!
# Pullback of the identity simplex

The restriction of the pulled back simplex resolution comes with two
maps from the constant sheaf. The simplex in the source gives the same
map as ordinary pullback of the simplex in the target. The proof compares
the two adjunctions by evaluation on whole levels.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplexResolution

private theorem homEquiv_comparison
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {S : C ⥤ B} {T : C ⥤ A} {P : B ⥤ C} {Q : A ⥤ C} {L : A ⥤ B} {G : B ⥤ A}
    (a : S ⊣ P) (b : T ⊣ Q) (d : L ⊣ G) (σ : P ≅ G ⋙ Q)
    {U : C} {V : B} (h : L.obj (T.obj U) ⟶ V) :
    a.homEquiv U V (((a.ofNatIsoRight σ).leftAdjointUniq (b.comp d)).hom.app U ≫ h) ≫
      σ.hom.app V = b.homEquiv U (G.obj V) (d.homEquiv _ _ h) := by
  rw [← Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app, ← Adjunction.homEquiv_unit,
    Adjunction.comp_homEquiv, Equiv.trans_apply]

private theorem homEquiv_comparison_map
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {S : C ⥤ B} {T : C ⥤ A} {P : B ⥤ C} {Q : A ⥤ C} {L : A ⥤ B} {G : B ⥤ A}
    (a : S ⊣ P) (b : T ⊣ Q) (d : L ⊣ G) (σ : P ≅ G ⋙ Q)
    {U : C} {V : B} {W Z : A} (z : T.obj U ⟶ W) (k : L.obj W ⟶ V)
    (e : W ⟶ Z) (l : Z ⟶ G.obj V) (hk : d.homEquiv _ _ k = e ≫ l) :
    a.homEquiv U V (((a.ofNatIsoRight σ).leftAdjointUniq (b.comp d)).hom.app U ≫
        L.map z ≫ k) ≫ σ.hom.app V = b.homEquiv _ _ (z ≫ e) ≫ Q.map l := by
  rw [homEquiv_comparison, Adjunction.homEquiv_naturality_left, hk, ← Category.assoc,
    Adjunction.homEquiv_naturality_right]

variable {X Y : SimplicialObject Scheme.{u}} (f : Y ⟶ X) (R : Ab.{u + 1}) (p : ℕ)

private theorem systemSheafIso_pullbackComparison (n : ℕ) :
    (systemSheafIso Y R n).hom ≫ (pullbackComparison f R).app n =
      (sheafOfSystemPullback f Ab.{u + 1}).hom.app (system R n) ≫
        (inverseImage f).map (systemSheafIso X R n).hom :=
  Iso.hom_inv_id_assoc _ _

/-- Evaluation of the comparison of simplex resolutions at the identity simplex. -/
theorem sheafHomEquiv_pullback :
    sheafHomEquiv Y R p _ ((pullbackComparison f R).app (p + 1)) ≫
        ((levelSystemPushforward f Ab.{u + 1}).hom.app
          ((inverseImage f).obj ((sheafTower X R).obj (p + 1)))).app (op (op ⦋p⦌)) =
      sheafHomEquiv X R p _ ((siteAdjunction f Ab.{u + 1}).unit.app
        ((sheafTower X R).obj (p + 1))) := by
  let H := (systemSheafIso X R (p + 1)).hom
  let P := (sheafTower X R).obj (p + 1)
  let A := siteAdjunction f Ab.{u + 1}
  have he : A.homEquiv _ _ ((inverseImage f).map H) = H ≫ A.unit.app P := by
    rw [Adjunction.homEquiv_unit]
    exact A.unit_naturality H
  have h := homEquiv_comparison (systemAdjunction Y Ab.{u + 1})
    (systemAdjunction X Ab.{u + 1}) A (levelSystemPushforward f Ab.{u + 1})
    ((inverseImage f).map H)
  erw [he] at h
  erw [sheafHomEquiv_system, sheafHomEquiv_system, systemSheafIso_pullbackComparison,
    Category.assoc, ← NatTrans.comp_app]
  exact congrArg (fun k => systemGenerator R p ≫ k.app (op (op ⦋p⦌))) h

/-- The identity simplex is preserved by the canonical base change comparison. -/
theorem levelGenerator_pullback :
    (ordinaryPullbackConstant (f.app (op ⦋p⦌))).hom.app R ≫
        (ordinaryPullback (f.app (op ⦋p⦌))).map (levelGenerator X R p) ≫
          (inverseImageRestriction f (op ⦋p⦌)).hom.app ((sheafTower X R).obj (p + 1)) =
      levelGenerator Y R p ≫
        (restrictSheaf Y (op ⦋p⦌) Ab.{u + 1}).map ((pullbackComparison f R).app (p + 1)) := by
  let n := op ⦋p⦌
  let P := (sheafTower X R).obj (p + 1)
  let F := (inverseImage f).obj P
  let a := constantSheafAdj (Y.obj n).smallEtaleTopology Ab.{u + 1} (isTerminalIdentity (Y.obj n))
  let b := constantSheafAdj (X.obj n).smallEtaleTopology Ab.{u + 1} (isTerminalIdentity (X.obj n))
  let d := ordinaryAdjunction (f.app n)
  let σ := ordinarySectionsPushforward (f.app n)
  apply (a.homEquiv R _).injective
  apply (cancel_mono (σ.hom.app ((restrictSheaf Y n Ab.{u + 1}).obj F))).mp
  refine (homEquiv_comparison_map a b d σ (levelGenerator X R p)
    ((inverseImageRestriction f n).hom.app P) _ _
    (inverseImageRestriction_homEquiv f n P)).trans ?_
  let t := (levelSections (X.obj n)).map ((sitePushforwardLevel f Ab.{u + 1} n).hom.app F)
  let u := (siteAdjunction f Ab.{u + 1}).unit.app P
  let v := (pullbackComparison f R).app (p + 1)
  refine (congrArg (· ≫ t) (levelGenerator_homEquiv X R p _ u)).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ σ.hom.app ((restrictSheaf Y n Ab.{u + 1}).obj F))
    (levelGenerator_homEquiv Y R p _ v)).symm
  exact (congrArg (· ≫ t) (sheafHomEquiv_pullback f R p).symm).trans
    ((Category.assoc _ _ _).trans
      (congrArg (sheafHomEquiv Y R p F v ≫ ·) (levelSystemPushforward_whole f n F)))

end EtaleHomotopy.SimplexResolution
