/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.FirstDifferentialTransition
public import Nyll.EtaleHomotopy.Descent.EtaleCochains
public import Nyll.EtaleHomotopy.Site.ResolutionGenerator

/-!
# Faces of the simplex generator

The boundary of the identity simplex is the alternating sum of its
faces. On sheaves on the ordinary étale site the summand for each
face is obtained by applying ordinary inverse image and the transition
of the simplicial coefficients to the identity simplex one degree down.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplexResolution

open EtaleOpen

variable (X : SimplicialObject Scheme.{u}) {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)
  (R : Ab.{u + 1}) (F : AbelianSheaf X)

/-- Pull a map from a constant sheaf along a simplex operator. -/
def alongSimplex
    (h : (constantSheaf (X.obj n).smallEtaleTopology Ab.{u + 1}).obj R ⟶
      (restrictSheaf X n Ab.{u + 1}).obj F) :
    (constantSheaf (X.obj m).smallEtaleTopology Ab.{u + 1}).obj R ⟶
      (restrictSheaf X m Ab.{u + 1}).obj F :=
  (ordinaryPullbackConstant (X.map a)).hom.app R ≫
    (ordinaryPullback (X.map a)).map h ≫ (levelTransition X a).app F

/-- The transition on morphisms out of a constant sheaf is the transition on sections. -/
theorem alongSimplex_homEquiv
    (h : (constantSheaf (X.obj n).smallEtaleTopology Ab.{u + 1}).obj R ⟶
      (restrictSheaf X n Ab.{u + 1}).obj F) :
    (constantSheafAdj _ _ (isTerminalIdentity (X.obj m))).homEquiv R _
        (alongSimplex X a R F h) =
      (constantSheafAdj _ _ (isTerminalIdentity (X.obj n))).homEquiv R _ h ≫
        F.obj.map ((whole X).map a).op := by
  let σ := ordinarySectionsPushforward (X.map a)
  apply (cancel_mono (σ.hom.app ((restrictSheaf X m Ab.{u + 1}).obj F))).mp
  unfold alongSimplex ordinaryPullbackConstant
  erw [← Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app, ← Adjunction.homEquiv_unit,
    Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left,
    levelTransition_homEquiv, Adjunction.homEquiv_naturality_right,
    levelDirectTransition_whole, Category.assoc]

variable (p : ℕ)

/-- The image of the identity simplex under a face map. -/
abbrev faceGenerator (i : Fin (p + 2)) :=
  alongSimplex X (SimplexCategory.δ i).op R ((sheafTower X R).obj (p + 1)) (levelGenerator X R p)

/-- The alternating boundary, expressed on the ordinary étale site of the next level. -/
theorem levelGenerator_boundary :
    levelGenerator X R (p + 1) ≫
        (restrictSheaf X (op ⦋p + 1⦌) Ab.{u + 1}).map ((sheafTower X R).d (p + 1)) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • faceGenerator X R p i := by
  let P := (sheafTower X R).obj (p + 1)
  let A := constantSheafAdj (X _⦋p + 1⦌).smallEtaleTopology Ab.{u + 1}
    (isTerminalIdentity (X _⦋p + 1⦌))
  have hd : sheafHomEquiv X R (p + 1) P ((sheafTower X R).d (p + 1)) =
      sheafHomEquiv X R p P (𝟙 _) ≫ (wholeCochains P.obj).d p (p + 1) := by
    simpa only [Category.comp_id] using sheafHomEquiv_d X R p P (𝟙 _)
  have hg := levelGenerator_homEquiv X R p P (𝟙 _)
  rw [(restrictSheaf X (op ⦋p⦌) Ab.{u + 1}).map_id, Category.comp_id] at hg
  apply (A.homAddEquiv R ((restrictSheaf X (op ⦋p + 1⦌) Ab.{u + 1}).obj P)).injective
  rw [map_sum, Adjunction.homAddEquiv_apply, levelGenerator_homEquiv, hd, wholeCochains_d,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, Adjunction.homAddEquiv_apply, faceGenerator, alongSimplex_homEquiv, hg,
    Preadditive.comp_zsmul]
  rfl

end EtaleHomotopy.SimplexResolution
