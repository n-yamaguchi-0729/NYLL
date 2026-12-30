/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SheafResolution
public import Mathlib.Algebra.Homology.Opposite

/-!
# Alternating cochains on a simplicial scheme

Pairing the simplex resolution with a sheaf gives the alternating cochain
complex of sections on whole levels. In particular that complex is exact
in every positive degree for injective coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open EtaleOpen

variable {X : SimplicialObject Scheme.{u}} {A : Type*} [Category* A] [Preadditive A]

/-- The alternating cochains of sections on the whole simplicial levels. -/
abbrev wholeCochains (F : (EtaleOpen X)ᵒᵖ ⥤ A) : CochainComplex A ℕ :=
  ((alternatingFaceMapComplex _).obj (whole X ⋙ F.rightOp)).unop

/-- The differential is the alternating sum of the pullbacks along faces. -/
theorem wholeCochains_d (F : (EtaleOpen X)ᵒᵖ ⥤ A) (n : ℕ) :
    (wholeCochains F).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F.map ((whole X).map (SimplexCategory.δ i).op).op := by
  change (((alternatingFaceMapComplex _).obj (whole X ⋙ F.rightOp)).d (n + 1) n).unop = _
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, unop_sum]
  rfl

namespace SimplexResolution

variable (X) (R : Ab.{u + 1}) (n : ℕ)

/-- Under the Yoneda equivalence, the chain boundary induces the cochain differential. -/
theorem homEquiv_boundary (F : (EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1}) (f : term X R n ⟶ F) :
    homEquiv X R (n + 1) F (d X R (n + 1) ≫ f) =
      homEquiv X R n F f ≫ (wholeCochains F).d n (n + 1) := by
  let T := (whole X).obj (op ⦋n + 1⦌)
  let S := SSet.stdSimplex.{0}.obj ⦋n + 1⦌
  change S.ιChainComplex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) ≫
    (S.chainComplex R).d (n + 1) n ≫ f.app (op T) = _
  erw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, wholeCochains_d, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  refine congrArg (fun x => (-1 : ℤ) ^ i.val • x) ?_
  let a := (whole X).map (SimplexCategory.δ i).op
  let V := (whole X).obj (op ⦋n⦌)
  change _ = (ι R V (𝟙 _) ≫ f.app (op V)) ≫ F.map a.op
  erw [Category.assoc, ← f.naturality a.op, ι_map_assoc]
  rfl

variable (I : AbelianSheaf X)

/-- The representability equivalence for the sheafified terms preserves zero. -/
theorem sheafHomEquiv_zero : sheafHomEquiv X R n I 0 = 0 := by
  unfold sheafHomEquiv
  erw [Equiv.trans_apply, Adjunction.homAddEquiv_zero]
  let T := (whole X).obj (op ⦋n⦌)
  change ι R T (𝟙 _) ≫ (0 : _ ⟶ I.obj.obj (op T)) = _
  erw [comp_zero]

/-- The boundary comparison after sheafification. -/
theorem sheafHomEquiv_d (f : (sheafTower X R).obj (n + 1) ⟶ I) :
    sheafHomEquiv X R (n + 1) I ((sheafTower X R).d (n + 1) ≫ f) =
      sheafHomEquiv X R n I f ≫ (wholeCochains I.obj).d n (n + 1) := by
  let a := sheafificationAdjunction (etaleTopology X) Ab.{u + 1}
  exact (congrArg (homEquiv X R (n + 1) I.obj)
    (a.homEquiv_naturality_left (d X R (n + 1)) f)).trans
      (homEquiv_boundary X R n I.obj _)

end SimplexResolution

open SimplexResolution

variable (I : AbelianSheaf X) [Injective I] (n : ℕ)

/-- A morphism into positive-degree cocycles of an injective sheaf lifts to cochains. -/
theorem wholeCochains_lift {R : Ab.{u + 1}} (z : R ⟶ (wholeCochains I.obj).X (n + 1))
    (hz : z ≫ (wholeCochains I.obj).d (n + 1) (n + 2) = 0) :
    ∃ y : R ⟶ (wholeCochains I.obj).X n, y ≫ (wholeCochains I.obj).d n (n + 1) = z := by
  let E := sheafHomEquiv X R (n + 1) I
  let f := E.symm z
  have ef : sheafHomEquiv X R (n + 1) I f = z := E.apply_symm_apply _
  have hf : (sheafTower X R).d (n + 2) ≫ f = 0 := by
    apply (sheafHomEquiv X R (n + 2) I).injective
    erw [sheafHomEquiv_d, ef, hz, sheafHomEquiv_zero]
  let h := (sheafTower X R).exact (n + 1)
  let g := h.descToInjective f hf
  refine ⟨sheafHomEquiv X R n I g, ?_⟩
  have hg : (sheafTower X R).d (n + 1) ≫ g = f := h.comp_descToInjective f hf
  exact (sheafHomEquiv_d X R n I g).symm.trans ((congrArg E hg).trans ef)

/-- The alternating cochains of an injective sheaf are exact in positive degrees. -/
theorem wholeCochains_exactAt_succ : (wholeCochains I.obj).ExactAt (n + 1) := by
  let S := (wholeCochains I.obj).sc' n (n + 1) (n + 2)
  apply ((wholeCochains I.obj).exactAt_iff' n (n + 1) (n + 2)
    (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ _)).mpr
  apply S.exact_iff_epi_toCycles.mpr
  obtain ⟨y, hy⟩ := wholeCochains_lift I n S.iCycles S.iCycles_g
  have : IsSplitEpi S.toCycles := by
    refine IsSplitEpi.mk' ⟨y, ?_⟩
    rw [← cancel_mono S.iCycles, Category.assoc, S.toCycles_i, Category.id_comp]
    exact hy
  infer_instance

end EtaleHomotopy
