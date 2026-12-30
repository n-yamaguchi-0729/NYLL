/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange
import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.CechVanishing
import StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.ModuleValuedAlternatingComparison

/-!
# Čech coboundaries on an affine open

The ordered Čech complex of a quasi-coherent module computes sheaf cohomology.
Affine vanishing then makes each degree-one cocycle a coboundary.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Cohomology.CechSheaf

universe u

namespace AlgebraicCurves

variable {X : Scheme.{u}} (N : SheafOfModules X.ringCatSheaf)
  (U : X.Opens) (hU : IsAffineOpen U) {ι : Type u} [LinearOrder ι] (P : ι → X.Opens)
  (hPU : ∀ i, P i ≤ U) (haff : ∀ i, IsAffineOpen (P i)) (hCov : U = ⨆ i, P i)

include hU hPU haff in
omit [LinearOrder ι] in
private theorem finiteIntersectionsAffine (r : ℕ) (i : Fin (r + 1) → ι) :
    IsAffineOpen (⨅ k, P (i k)) := by
  have : IsAffine U.toScheme := hU
  have hle : (⨅ k, P (i k)) ≤ U := (iInf_le _ 0).trans (hPU (i 0))
  have hQ : IsAffineOpen (U.ι ⁻¹ᵁ (⨅ k, P (i k))) := by
    rw [Stacks.Cech.preimage_iInf]
    refine IsAffineOpen.iInf fun k => ?_
    rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, U.ι.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr (hPU (i k))]
    exact haff (i k)
  rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, U.ι.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_eq_right.mpr hle] at hQ
  exact hQ

attribute [local instance] HasDerivedCategory.standard

include hU hPU haff hCov in
private theorem ordOneCoboundary [N.IsQuasicoherent]
    (c : CechCochains.OrdCochain (X := TopCat.of X) P (abSections N) 1)
    (hc : CechCochains.ordD (X := TopCat.of X) P (abSections N) 1 c = 0) :
    ∃ v : CechCochains.OrdCochain (X := TopCat.of X) P (abSections N) 0,
      CechCochains.ordD (X := TopCat.of X) P (abSections N) 0 v = c := by
  let C := orderedModuleComplex U P hCov N
  have h1 := Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X N U hU 1 (by decide)
  have hC : IsZero (C.homology 1) :=
    ((Stacks.Cohomology.CechVanishing.isZero_Hgroup_iff_isZero_cechHomology
      X U P hCov (finiteIntersectionsAffine U hU P hPU haff) N 1).mp h1).of_iso
      (orderedCechHomologyModuleIso U P hCov N 1)
  have hShort := ((C.exactAt_iff' 0 1 2 (by simp only [CochainComplex.prev_nat_succ])
    (by
      simp only [CochainComplex.next]
      rfl)).mp
    ((C.exactAt_iff_isZero_homology 1).mpr hC))
  have hExact := (ShortComplex.moduleCat_exact_iff _).mp hShort
  have hg : ((C.sc' 0 1 2).g) = ordModuleDiff U P hCov N 1 :=
    orderedModuleComplex_d U P hCov N 1
  have hf : ((C.sc' 0 1 2).f) = ordModuleDiff U P hCov N 0 :=
    orderedModuleComplex_d U P hCov N 0
  obtain ⟨v, hv⟩ := hExact c (by rw [hg]; exact hc)
  exact ⟨v, by rw [hf] at hv; exact hv⟩


private noncomputable def edgeCochain (u : ∀ i j : ι, Γ(N, P i ⊓ P j)) :
    CechCochains.OrdCochain (X := TopCat.of X) P (abSections N) 1 :=
  fun t => CechCochains.restr (abSections N)
    (show CechCochains.inter P t.val ≤ P (t.val 0) ⊓ P (t.val 1) from
      le_inf (iInf_le _ 0) (iInf_le _ 1)) (u (t.val 0) (t.val 1))

private theorem ordEdgeCochain_closed (u : ∀ i j : ι, Γ(N, P i ⊓ P j))
    (hcoc : ∀ i j k : ι, i < j → j < k →
      CechCochains.restr (abSections N) (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          P i ⊓ P j ⊓ P k ≤ P j ⊓ P k) (u j k)
        - CechCochains.restr (abSections N) (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          P i ⊓ P j ⊓ P k ≤ P i ⊓ P k) (u i k)
        + CechCochains.restr (abSections N) (inf_le_left : P i ⊓ P j ⊓ P k ≤ P i ⊓ P j) (u i j) =
          0) :
    CechCochains.ordD (X := TopCat.of X) P (abSections N) 1 (edgeCochain N P u) = 0 := by
  funext t
  have ho := hcoc (t.val 0) (t.val 1) (t.val 2) (t.property (by decide)) (t.property (by decide))
  have hle : CechCochains.inter P t.val ≤ P (t.val 0) ⊓ P (t.val 1) ⊓ P (t.val 2) :=
    le_inf (le_inf (iInf_le _ 0) (iInf_le _ 1)) (iInf_le _ 2)
  have hZero := congrArg (CechCochains.restr (abSections N) hle) ho
  change (∑ k : Fin 3, ((-1 : ℤ) ^ (k : ℕ)) • CechCochains.restr (abSections N)
    (CechCochains.inter_le_omit P t.val k)
    (edgeCochain N P u ⟨t.val ∘ k.succAbove, CechCochains.strictMono_omit t.property k⟩)) = 0
  rw [Fin.sum_univ_three]
  simp only [show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl,
    show ((2 : Fin 3) : ℕ) = 2 from rfl, pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by decide,
    one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, edgeCochain]
  let G : TopCat.Presheaf AddCommGrpCat (TopCat.of X) := abSections N
  change CechCochains.restr G _ (CechCochains.restr G _
      (u (t.val 1) (t.val 2))) -
    CechCochains.restr G _ (CechCochains.restr G _
      (u (t.val 0) (t.val 2))) +
    CechCochains.restr G _ (CechCochains.restr G _
      (u (t.val 0) (t.val 1))) = 0
  have h₀ : CechCochains.inter P (t.val ∘ (0 : Fin 3).succAbove) ≤
      P (t.val 1) ⊓ P (t.val 2) := le_inf (iInf_le _ 0) (iInf_le _ 1)
  have h₁ : CechCochains.inter P (t.val ∘ (1 : Fin 3).succAbove) ≤
      P (t.val 0) ⊓ P (t.val 2) := le_inf (iInf_le _ 0) (iInf_le _ 1)
  have h₂ : CechCochains.inter P (t.val ∘ (2 : Fin 3).succAbove) ≤
      P (t.val 0) ⊓ P (t.val 1) := le_inf (iInf_le _ 0) (iInf_le _ 1)
  have e₀ := CechCochains.restr_restr G h₀ (CechCochains.inter_le_omit P t.val 0) (u (t.val 1)
    (t.val 2))
  have e₁ := CechCochains.restr_restr G h₁ (CechCochains.inter_le_omit P t.val 1) (u (t.val 0)
    (t.val 2))
  have e₂ := CechCochains.restr_restr G h₂ (CechCochains.inter_le_omit P t.val 2) (u (t.val 0)
    (t.val 1))
  refine (congrArg₂ (· + ·) (congrArg₂ (· - ·) e₀ e₁) e₂).trans ?_
  change CechCochains.restr G hle
      (CechCochains.restr G _ (u (t.val 1) (t.val 2)) -
        CechCochains.restr G _ (u (t.val 0) (t.val 2)) +
        CechCochains.restr G _ (u (t.val 0) (t.val 1))) =
    CechCochains.restr G hle 0 at hZero
  have r₀ := (CechCochains.restr_restr G
    (le_inf (inf_le_left.trans inf_le_right) inf_le_right) hle (u (t.val 1) (t.val 2))).symm
  have r₁ := (CechCochains.restr_restr G
    (le_inf (inf_le_left.trans inf_le_left) inf_le_right) hle (u (t.val 0) (t.val 2))).symm
  have r₂ := (CechCochains.restr_restr G inf_le_left hle (u (t.val 0) (t.val 1))).symm
  refine (congrArg₂ (· + ·) (congrArg₂ (· - ·) r₀ r₁) r₂).trans ?_
  simpa only [map_add, map_sub, map_zero] using hZero


private def coordinateVertex (i : ι) : CechCochains.OrdIndex (I := ι) 0 :=
  ⟨fun _ => i, Fin.strictMono_iff_lt_succ.mpr fun k => Fin.elim0 k⟩

private def coordinateEdge (i j : ι) (h : i < j) : CechCochains.OrdIndex (I := ι) 1 :=
  ⟨![i, j], Fin.strictMono_iff_lt_succ.mpr fun k =>
    (Subsingleton.elim (0 : Fin 1) k) ▸ h⟩

private theorem vertexLeIntersection (i : ι) : P i ≤
  CechCochains.inter P (coordinateVertex i).val :=
  le_iInf fun _ => le_rfl

private theorem edgeLeIntersection (i j : ι) (h : i < j) :
    P i ⊓ P j ≤ CechCochains.inter P (coordinateEdge i j h).val := by
  refine le_iInf fun k => ?_
  fin_cases k
  · exact inf_le_left
  · exact inf_le_right

private theorem restrVertexCongr (G : TopCat.Presheaf AddCommGrpCat (TopCat.of X))
    (b : CechCochains.OrdCochain (X := TopCat.of X) P G 0)
    {s t : CechCochains.OrdIndex (I := ι) 0} {W : X.Opens} (e : s = t)
    (h : W ≤ CechCochains.inter P s.val) (h' : W ≤ CechCochains.inter P t.val) :
    CechCochains.restr G h (b s) = CechCochains.restr G h' (b t) := by
  subst t
  rfl

private theorem sectionsOfEdgeCoboundary (u : ∀ i j : ι, Γ(N, P i ⊓ P j))
    (b : CechCochains.OrdCochain (X := TopCat.of X) P (abSections N) 0)
    (hb : CechCochains.ordD (X := TopCat.of X) P (abSections N) 0 b = edgeCochain N P u) :
    ∃ v : ∀ i : ι, Γ(N, P i), ∀ i j : ι, i < j →
      u i j = CechCochains.restr (abSections N) (inf_le_right : P i ⊓ P j ≤ P j) (v j)
        - CechCochains.restr (abSections N) (inf_le_left : P i ⊓ P j ≤ P i) (v i) := by
  let G : TopCat.Presheaf AddCommGrpCat (TopCat.of X) := abSections N
  let v (i : ι) : Γ(N, P i) :=
    CechCochains.restr G (vertexLeIntersection P i) (b (coordinateVertex i))
  refine ⟨v, fun i j hij => ?_⟩
  let t := coordinateEdge i j hij
  let hE := edgeLeIntersection P i j hij
  have hx := congrArg (fun z : CechCochains.OrdCochain (X := TopCat.of X) P G 1 =>
    CechCochains.restr G hE (z t)) hb
  have hRight : CechCochains.restr G hE (edgeCochain N P u t) = u i j := by
    change CechCochains.restr G hE (CechCochains.restr G _ (u i j)) = u i j
    exact (CechCochains.restr_restr G _ hE _).trans (Stacks.Cech.restr_self G _ _)
  have hx' := hx.trans hRight
  have h₀ :
      (⟨t.val ∘ (0 : Fin 2).succAbove, CechCochains.strictMono_omit t.property 0⟩ :
        CechCochains.OrdIndex (I := ι) 0) = coordinateVertex j := by
    apply Subtype.ext
    funext k
    fin_cases k
    rfl
  have h₁ :
      (⟨t.val ∘ (1 : Fin 2).succAbove, CechCochains.strictMono_omit t.property 1⟩ :
        CechCochains.OrdIndex (I := ι) 0) = coordinateVertex i := by
    apply Subtype.ext
    funext k
    fin_cases k
    rfl
  refine hx'.symm.trans ?_
  change CechCochains.restr G hE (∑ k : Fin 2, ((-1 : ℤ) ^ (k : ℕ)) •
      CechCochains.restr G (CechCochains.inter_le_omit P t.val k)
        (b ⟨t.val ∘ k.succAbove, CechCochains.strictMono_omit t.property k⟩)) =
    CechCochains.restr G (inf_le_right : P i ⊓ P j ≤ P j) (v j) -
      CechCochains.restr G (inf_le_left : P i ⊓ P j ≤ P i) (v i)
  rw [Fin.sum_univ_two]
  simp only [show ((0 : Fin 2) : ℕ) = 0 from rfl, show ((1 : Fin 2) : ℕ) = 1 from rfl,
    pow_zero, pow_one, one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, map_sub]
  dsimp only [v]
  rw [CechCochains.restr_restr G, CechCochains.restr_restr G,
    CechCochains.restr_restr G, CechCochains.restr_restr G]
  exact congrArg₂ (· - ·)
    (restrVertexCongr P G b h₀ _ _) (restrVertexCongr P G b h₁ _ _)


/-- A degree-one Čech cocycle of a locally trivial module on an affine open is a coboundary. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_eq_sub_of_cocycle_of_isAffineOpen
    {X : Scheme.{u}} (N : X.Modules)
    (htriv : ∀ p : X, ∃ W : X.Opens, p ∈ W ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj N ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (U : X.Opens) (hU : IsAffineOpen U) {ι : Type u} [Finite ι] [LinearOrder ι] (P : ι → X.Opens)
    (hPU : ∀ i, P i ≤ U) (haff : ∀ i, IsAffineOpen (P i)) (hcov : U ≤ ⨆ i, P i)
    (u : ∀ i j : ι, Γ(N, P i ⊓ P j))
    (hcoc : ∀ i j k : ι, i < j → j < k →
      N.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          P i ⊓ P j ⊓ P k ≤ P j ⊓ P k)).op (u j k)
        - N.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          P i ⊓ P j ⊓ P k ≤ P i ⊓ P k)).op (u i k)
        + N.presheaf.map (homOfLE (inf_le_left : P i ⊓ P j ⊓ P k ≤ P i ⊓ P j)).op (u i j) = 0) :
    ∃ v : ∀ i : ι, Γ(N, P i), ∀ i j : ι, i < j →
      u i j = N.presheaf.map (homOfLE (inf_le_right : P i ⊓ P j ≤ P j)).op (v j)
        - N.presheaf.map (homOfLE (inf_le_left : P i ⊓ P j ≤ P i)).op (v i) := by
  have : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_locallyTrivial N htriv
  have hCover : U = ⨆ i, P i := le_antisymm hcov (iSup_le hPU)
  have hClosed := ordEdgeCochain_closed N P u hcoc
  obtain ⟨b, hb⟩ := ordOneCoboundary N U hU P hPU haff hCover (edgeCochain N P u) hClosed
  exact sectionsOfEdgeCoboundary N P u b hb

end AlgebraicCurves
