/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementCochains
public import Nyll.EtaleHomotopy.Descent.Resolution
public import Nyll.EtaleHomotopy.Site.TowerComparison
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Comparing the hypercover resolution with cochains of sections

Evaluation on the universal simplex intertwines precomposition by the
boundary with the alternating differential of sections. It also
intertwines a refinement of the resolutions with the usual pullback
on cochains.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : Scheme.{u}} (R : Ab.{u + 1})

namespace EtaleDiagram

variable {U V : EtaleDiagram X allDegrees} (φ : U.Hom V (𝟙 X))

/-- A refinement on one degree of the presheaf of chains. -/
def Hom.mapChainTerm (n : ℕ) : U.chainTerm R n ⟶ V.chainTerm R n :=
  Functor.whiskerRight (φ.mapSectionChains R) (HomologicalComplex.eval _ _ n)

@[reassoc]
theorem Hom.mapChainTerm_ε : φ.mapChainTerm R 0 ≫ V.chainε R = U.chainε R := by
  apply NatTrans.ext
  funext T
  exact chainComplexMap_chainAugmentation _ R (φ.mapSectionPresheaf.app T)

@[reassoc]
theorem Hom.chainBoundary_mapChainTerm (n : ℕ) :
    U.chainBoundary R n ≫ φ.mapChainTerm R n =
      φ.mapChainTerm R (n + 1) ≫ V.chainBoundary R n := by
  apply NatTrans.ext
  funext T
  exact (((φ.mapSectionChains R).app T).comm (n + 1) n).symm

variable {R} (U) {n : ℕ} {F : X.Etaleᵒᵖ ⥤ Ab.{u + 1}}

/-- Evaluate a map of chain presheaves on an arbitrary simplex by restriction
from the universal one. -/
theorem ι_chainHomEquiv (f : U.chainTerm R n ⟶ F) {T : X.Etale}
    (x : U.sections T.hom _⦋n⦌) :
    (U.sections T.hom).ιChainComplex x ≫ f.app (op T) =
      U.chainHomEquiv R n F f ≫ F.map (U.sectionArrow x).op := by
  have e : U.chainLift (U.chainHomEquiv R n F f) = f :=
    (U.chainHomEquiv R n F).symm_apply_apply f
  conv_lhs => rw [← e]
  exact Sigma.ι_comp_desc _ _

end EtaleDiagram

namespace Hypercover

variable {U V : Hypercover X} (φ : U ⟶ V)

/-- The map of augmented presheaf resolutions is the identity on the augmentation target. -/
def mapAugmentedTerm : ∀ n, U.augmentedTerm R n ⟶ V.augmentedTerm R n
  | 0 => 𝟙 _
  | n + 1 => φ.down.mapChainTerm R n

@[reassoc]
theorem augmentedBoundary_mapAugmentedTerm (n : ℕ) :
    U.augmentedBoundary R n ≫ mapAugmentedTerm R φ n =
      mapAugmentedTerm R φ (n + 1) ≫ V.augmentedBoundary R n := by
  cases n with
  | zero => exact (Category.comp_id _).trans (φ.down.mapChainTerm_ε R).symm
  | succ n => exact φ.down.chainBoundary_mapChainTerm R n

/-- The induced comparison of the exact sheaf resolutions. -/
def refinementComparison : (V.sheafResolution R).Comparison (U.sheafResolution R) (𝟭 _) where
  app n := (presheafToSheaf X.smallEtaleTopology Ab.{u + 1}).map (mapAugmentedTerm R φ n)
  comm n := by
    let L := presheafToSheaf X.smallEtaleTopology Ab.{u + 1}
    exact (L.map_comp _ _).symm.trans
      ((congrArg L.map (augmentedBoundary_mapAugmentedTerm R φ n)).trans (L.map_comp _ _))

variable (U) (n : ℕ) (F : X.Etaleᵒᵖ ⥤ Ab.{u + 1})

/-- Precomposition by the chain differential gives the cochain differential. -/
theorem chainHomEquiv_boundary (f : U.chainTerm R n ⟶ F) :
    U.chainHomEquiv R (n + 1) F (U.chainBoundary R n ≫ f) =
      U.chainHomEquiv R n F f ≫ ((sectionCochains F).obj (op U)).d n (n + 1) := by
  let T := U.levelOpen (n + 1)
  change (U.sections T.hom).ιChainComplex (U.universalSimplex (n + 1)) ≫
    ((U.sections T.hom).chainComplex R).d (n + 1) n ≫ f.app (op T) = _
  erw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, sectionCochains_d,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  let x := (U.sections T.hom).δ i (U.universalSimplex (n + 1))
  have e : U.sectionArrow x = U.levels.δ i :=
    MorphismProperty.Over.Hom.ext (Category.id_comp _)
  erw [U.ι_chainHomEquiv f x, e]
  rfl

variable {U}

/-- Precomposition by a refinement gives the ordinary pullback of cochains. -/
theorem chainHomEquiv_refinement (f : V.chainTerm R n ⟶ F) :
    U.chainHomEquiv R n F (φ.down.mapChainTerm R n ≫ f) =
      V.chainHomEquiv R n F f ≫ ((sectionCochains F).map φ.op).f n := by
  let T := U.levelOpen n
  let g := φ.down.mapSectionPresheaf.app (op T)
  change (U.sections T.hom).ιChainComplex (U.universalSimplex n) ≫
    (SSet.chainComplexMap g R).f n ≫ f.app (op T) = _
  let x := g.app (op ⦋n⦌) (U.universalSimplex n)
  have e : V.sectionArrow x = φ.down.levels.app (op ⦋n⦌) :=
    MorphismProperty.Over.Hom.ext (Category.id_comp _)
  erw [SSet.ι_chainComplexMap_f_assoc, V.ι_chainHomEquiv f x, e, sectionCochains_map_f]
  rfl

variable (U) (I : LevelSheaf X)

theorem sheafResolutionHomEquiv_zero : U.sheafResolutionHomEquiv R n I 0 = 0 := by
  unfold sheafResolutionHomEquiv
  erw [Equiv.trans_apply, Adjunction.homAddEquiv_zero]
  change (U.sections (U.levelOpen n).hom).ιChainComplex (R := R) (U.universalSimplex n) ≫
    (0 : _ ⟶ I.obj.obj (op (U.levelOpen n))) = _
  erw [comp_zero]

/-- The differential comparison after sheafification. -/
theorem sheafResolutionHomEquiv_d (f : (U.sheafResolution R).obj (n + 1) ⟶ I) :
    U.sheafResolutionHomEquiv R (n + 1) I ((U.sheafResolution R).d (n + 1) ≫ f) =
      U.sheafResolutionHomEquiv R n I f ≫
        ((sectionCochains I.obj).obj (op U)).d n (n + 1) := by
  let a := sheafificationAdjunction X.smallEtaleTopology Ab.{u + 1}
  exact (congrArg (U.chainHomEquiv R (n + 1) I.obj)
    (a.homEquiv_naturality_left (U.chainBoundary R n) f)).trans
      (U.chainHomEquiv_boundary R n I.obj _)

variable {U}

/-- The refinement comparison after sheafification. -/
theorem sheafResolutionHomEquiv_refinement (f : (V.sheafResolution R).obj (n + 1) ⟶ I) :
    U.sheafResolutionHomEquiv R n I ((refinementComparison R φ).app (n + 1) ≫ f) =
      V.sheafResolutionHomEquiv R n I f ≫ ((sectionCochains I.obj).map φ.op).f n := by
  let a := sheafificationAdjunction X.smallEtaleTopology Ab.{u + 1}
  exact (congrArg (U.chainHomEquiv R n I.obj)
    (a.homEquiv_naturality_left (φ.down.mapChainTerm R n) f)).trans
      (chainHomEquiv_refinement R φ n I.obj _)

end Hypercover

end EtaleHomotopy
