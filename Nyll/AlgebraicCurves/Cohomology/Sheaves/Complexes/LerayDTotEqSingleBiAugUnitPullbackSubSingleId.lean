/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayDoubleComplex
public import Nyll.AlgebraicCurves.Cohomology.Cech.OrderedAffineCoverCechOrdered

import StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.LinearCupProduct

/-!
# A cochain homotopy between the identity and the refinement augmentation
-/

@[expose] public section

namespace AlgebraicGeometry.OModulePresheaf.Leray

open CategoryTheory Scheme.OrderedAffineCover
open Stacks.Cech.LinearCupProduct (val_succAbove)

universe u

/-- Splitting the boundary of a joined simplex into its two blocks.
The offset in the second block supplies the sign of the total complex. -/
private theorem splitBoundary {G : Type*} [AddCommGroup G] {p q m : ℕ} (h : p + q = m)
    (v : Fin (m + 2) → G) (closed : ∑ j, ((-1 : ℤ) ^ j.val) • v j = 0) :
    ∑ j : Fin (p + 1), ((-1 : ℤ) ^ j.val) • v ⟨j, by omega⟩ =
      ((-1 : ℤ) ^ p) • ∑ j : Fin (q + 1), ((-1 : ℤ) ^ j.val) • v ⟨p + 1 + j, by omega⟩ := by
  let e : Fin (p + 1) ⊕ Fin (q + 1) ≃ Fin (m + 2) := finSumFinEquiv.trans (finCongr (by omega))
  rw [← e.sum_comp, Fintype.sum_sum_type] at closed
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib, ← closed]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun j _ => ?_)
  · have eq : e (.inl j) = ⟨j, by omega⟩ := Fin.ext rfl
    rw [eq]
  · have eq : e (.inr j) = ⟨p + 1 + j, by omega⟩ := Fin.ext rfl
    rw [eq]
    simp only [pow_add, pow_one, mul_neg_one, neg_mul, neg_smul, smul_smul]

section

variable {X : Scheme.{u}} (P W : X.OrderedAffineCover) (f : W.ι → P.ι)

/-- Ordered vertices of the first simplex followed by the refined vertices.
The tuple need not be increasing. -/
private def splice {p q m : ℕ} (s : P.Idx p) (t : W.Idx q) (h : p + q = m) :
    P.OIdx (m + 1) :=
  fun i => if hi : i.val ≤ p then s.val ⟨i, by omega⟩ else f (t.val ⟨i.val - p - 1, by omega⟩)

private theorem spliceLeft {p q n : ℕ} (s : P.Idx (p + 1)) (t : W.Idx q)
    (h : p + 1 + q = n + 1) (j : Fin (p + 2)) :
    P.oface (splice P W f s t h) ⟨j, by omega⟩ =
      splice P W f (P.face s j) t (m := n) (by omega) := by
  funext i
  rw [oface_apply]
  have skippedIndex := val_succAbove (⟨j, by omega⟩ : Fin (n + 3)) i
  simp only at skippedIndex
  dsimp only [splice, Scheme.OrderedOpenFamily.face, Function.comp_apply]
  split_ifs with a b c
  · apply congrArg s.val
    apply Fin.ext
    conv_rhs => rw [val_succAbove]
    simp only at skippedIndex ⊢
    split_ifs at * <;> omega
  · split_ifs at skippedIndex <;> omega
  · split_ifs at skippedIndex <;> omega
  · refine congrArg f (congrArg t.val (Fin.ext ?_))
    simp only at skippedIndex ⊢
    split_ifs at skippedIndex <;> omega

private theorem spliceRight {p q n : ℕ} (s : P.Idx p) (t : W.Idx (q + 1))
    (h : p + (q + 1) = n + 1) (j : Fin (q + 2)) :
    P.oface (splice P W f s t h) ⟨p + 1 + j, by omega⟩ =
      splice P W f s (W.face t j) (m := n) (by omega) := by
  funext i
  rw [oface_apply]
  have skippedIndex := val_succAbove (⟨p + 1 + j, by omega⟩ : Fin (n + 3)) i
  simp only at skippedIndex
  dsimp only [splice, Scheme.OrderedOpenFamily.face, Function.comp_apply]
  split_ifs with a b c
  · apply congrArg s.val
    apply Fin.ext
    simp only at skippedIndex ⊢
    split_ifs at skippedIndex <;> omega
  · split_ifs at skippedIndex <;> omega
  · split_ifs at skippedIndex <;> omega
  · refine congrArg f (congrArg t.val (Fin.ext ?_))
    conv_rhs => rw [val_succAbove]
    simp only at skippedIndex ⊢
    split_ifs at * <;> omega

end

theorem exists_dTot_eq_single_biAug_unitPullback_sub_single_id
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of R))
    (P W : X.OrderedAffineCover) (lam : W.ι → P.ι) (hlam : ∀ w, W.U w ≤ (𝟙 X) ⁻¹ᵁ P.U (lam w)) :
    (∀ z : ↥(LinearMap.ker ((OModulePresheaf.unit (𝟙 X ≫ π)).d P 0)),
        OModulePresheaf.Leray.biAug (𝟙 X) π P W 0 (OModulePresheaf.unitPullback (πX := 𝟙 X ≫ π) (𝟙
          X) W P lam hlam 0 z.val) =
          (fun στ : OModulePresheaf.Leray.BiIdx P W 0 0 => (X.presheaf.map (homOfLE ((inf_le_right :
            OModulePresheaf.Leray.biOpen (𝟙 X) P W 0 0 στ.1 στ.2 ≤ (𝟙 X) ⁻¹ᵁ P.inter στ.1).trans
              (Scheme.Hom.id_preimage (P.inter στ.1)).le)).op).hom (z.val στ.1) :
            OModulePresheaf.Leray.biC (𝟙 X) π P W 0 0)) ∧
    ∀ (n : ℕ) (z : ↥(LinearMap.ker ((OModulePresheaf.unit (𝟙 X ≫ π)).d P (n + 1)))),
      ∃ h : DoubleComplex.Tot (OModulePresheaf.Leray.LerayDblCpx (𝟙 X) π P W) n,
        DoubleComplex.dTot (OModulePresheaf.Leray.LerayDblCpx (𝟙 X) π P W) n h =
          Pi.single (M := fun i : DoubleComplex.Diag (n + 1) => (OModulePresheaf.Leray.LerayDblCpx
            (𝟙 X) π P W).C i.val.1 i.val.2)
              ⟨(0, n + 1), by omega⟩
              (OModulePresheaf.Leray.biAug (𝟙 X) π P W (n + 1)
                (OModulePresheaf.unitPullback (πX := 𝟙 X ≫ π) (𝟙 X) W P lam hlam (n + 1) z.val)) -
            Pi.single (M := fun i : DoubleComplex.Diag (n + 1) =>
              (OModulePresheaf.Leray.LerayDblCpx (𝟙 X) π P W).C i.val.1 i.val.2)
              ⟨(n + 1, 0), by omega⟩
              (fun στ : OModulePresheaf.Leray.BiIdx P W (n + 1) 0 => (X.presheaf.map (homOfLE
                ((inf_le_right :
                OModulePresheaf.Leray.biOpen (𝟙 X) P W (n + 1) 0 στ.1 στ.2 ≤ (𝟙 X) ⁻¹ᵁ P.inter
                  στ.1).trans
                  (Scheme.Hom.id_preimage (P.inter στ.1)).le)).op).hom (z.val στ.1)) := by
  classical
  let F := OModulePresheaf.unit (𝟙 X ≫ π)
  have covers {p q m : ℕ} (s : P.Idx p) (t : W.Idx q) (h : p + q = m) :
      biOpen (𝟙 X) P W p q s t ≤ Stacks.CechKunneth.inter P.U (splice P W lam s t h) := by
    refine le_iInf fun i => ?_
    unfold splice
    split
    · exact inf_le_right.trans ((Scheme.Hom.id_preimage _).le.trans (P.inter_le s _))
    · exact inf_le_left.trans ((W.inter_le t _).trans
        ((hlam _).trans (Scheme.Hom.id_preimage _).le))
  let cut {m p q : ℕ} (z : F.cochain P m) (s : P.Idx p) (t : W.Idx q) (h : p + q = m)
      (j : Fin (m + 2)) :=
    F.res ((covers s t h).trans (Stacks.CechKunneth.inter_le_comp P.U j.succAbove _))
      (F.oext P m z (P.oface (splice P W lam s t h) j))
  let left {m p q : ℕ} (z : F.cochain P m) (s : P.Idx p) (t : W.Idx q) (h : p + q = m) :=
    ∑ j : Fin (p + 1), ((-1 : ℤ) ^ j.val) • cut z s t h ⟨j, by omega⟩
  let right {m p q : ℕ} (z : F.cochain P m) (s : P.Idx p) (t : W.Idx q) (h : p + q = m) :=
    ∑ j : Fin (q + 1), ((-1 : ℤ) ^ j.val) • cut z s t h ⟨p + 1 + j, by omega⟩
  have balance {m p q : ℕ} (z : LinearMap.ker (F.d P m)) (s : P.Idx p) (t : W.Idx q)
      (h : p + q = m) : left z.val s t h = ((-1 : ℤ) ^ p) • right z.val s t h := by
    apply splitBoundary h (cut z.val s t h)
    have coc : Stacks.CechKunneth.d F.cechBasePresheaf P.U m (F.oext P m z.val) = 0 :=
      (CechCochains.c_chainMap P.U F.cechAb m z.val).symm.trans
        ((congrArg (F.oext P (m + 1)) (LinearMap.mem_ker.mp z.property)).trans (map_zero _))
    have eq := congrArg (F.res (covers s t h)) (congrFun coc (splice P W lam s t h))
    erw [od_apply, map_sum, Pi.zero_apply, map_zero] at eq
    refine Eq.trans ?_ eq
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [map_zsmul, res_res]
  have evaluate {m p q : ℕ} (z : F.cochain P m) (s : P.Idx p) (t : W.Idx q)
      (h : p + q = m) (j : Fin (m + 2)) {v : P.OIdx m}
      (eq : P.oface (splice P W lam s t h) j = v)
      (le : biOpen (𝟙 X) P W p q s t ≤ Stacks.CechKunneth.inter P.U v) :
      cut z s t h j = F.res le (F.oext P m z v) := by subst v; rfl
  have first {m : ℕ} (z : F.cochain P m) (s : P.Idx 0) (t : W.Idx m) (h : 0 + m = m) :
      left z s t h = biAug (𝟙 X) π P W m
        (unitPullback (πX := 𝟙 X ≫ π) (𝟙 X) W P lam hlam m z) (s,t) := by
    have omitted : P.oface (splice P W lam s t h) 0 = lam ∘ t.val := by
      funext i
      rw [oface_apply, Fin.succAbove_zero]
      unfold splice
      rw [dite_eq_right (show ¬i.succ.val ≤ 0 from Nat.not_succ_le_zero _), Function.comp_apply]
      exact congrArg lam (congrArg t.val (Fin.ext rfl))
    have le := (W.ointer_le_preimage_ointer_comp (𝟙 X) P lam hlam t.val).trans
      (Scheme.Hom.id_preimage _).le
    unfold left
    erw [Fin.sum_univ_one]
    rw [show (-1 : ℤ) ^ (0 : Fin 1).val = 1 from pow_zero _, one_zsmul]
    erw [evaluate z s t h 0 omitted (inf_le_left.trans le), biAug_apply,
      ← ores_ounitPullback_oext (𝟙 X ≫ π) (𝟙 X ≫ π) (𝟙 X) W P lam hlam m z,
      ores_apply, ounitPullback_apply, Scheme.Hom.id_app]
    exact (F.res_res inf_le_left le (F.oext P m z (lam ∘ t.val))).symm
  have last {m : ℕ} (z : F.cochain P m) (s : P.Idx m) (t : W.Idx 0) (h : m + 0 = m) :
      right z s t h = F.res (inf_le_right.trans (Scheme.Hom.id_preimage _).le) (z s) := by
    have omitted : P.oface (splice P W lam s t h) (Fin.last (m + 1)) = s.val := by
      funext i
      rw [oface_apply, Fin.succAbove_last]
      unfold splice
      rw [dite_eq_left (show i.castSucc.val ≤ m by simpa using i.isLt)]
      exact congrArg s.val (Fin.ext rfl)
    unfold right
    erw [Fin.sum_univ_one]
    rw [show (-1 : ℤ) ^ (0 : Fin 1).val = 1 from pow_zero _, one_zsmul]
    exact (evaluate z s t h _ omitted (inf_le_right.trans (Scheme.Hom.id_preimage _).le)).trans
      (congrArg (F.res _) (CechCochains.c_on_ord P.U F.cechAb z s))
  constructor
  · intro z
    funext st
    obtain ⟨s,t⟩ := st
    have eq := balance z s t rfl
    rw [pow_zero, one_smul, first, last] at eq
    exact eq
  intro n z
  let H : ∀ i : DoubleComplex.Diag n, biC (𝟙 X) π P W i.val.1 i.val.2 := fun i st =>
    ((-1 : ℤ) ^ i.val.1) • F.res (covers st.1 st.2 i.property)
      (F.oext P (n + 1) z.val (splice P W lam st.1 st.2 i.property))
  have horizontal {p q : ℕ} (s : P.Idx (p + 1)) (t : W.Idx q) (h : p + 1 + q = n + 1) :
      dH (𝟙 X) π P W p q (H ⟨(p,q), by omega⟩) (s,t) =
        ((-1 : ℤ) ^ p) • left z.val s t h := by
    rw [dH_apply']
    unfold left
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let le := inf_le_inf_left (W.inter t)
      (Scheme.Hom.preimage_mono (𝟙 X) (CechCochains.inter_le_omit P.U s.val j))
    rw [smul_comm ((-1 : ℤ) ^ p), evaluate z.val s t h _ (spliceLeft P W lam s t h j)
      (le.trans (covers (P.face s j) t (m := n) (by omega)))]
    change ((-1 : ℤ) ^ j.val) • F.res le (((-1 : ℤ) ^ p) • F.res _ _) = _
    erw [map_zsmul, res_res]
    rfl
  have vertical {p q : ℕ} (s : P.Idx p) (t : W.Idx (q + 1)) (h : p + (q + 1) = n + 1) :
      dV (𝟙 X) π P W p q (H ⟨(p,q), by omega⟩) (s,t) =
        ((-1 : ℤ) ^ p) • right z.val s t h := by
    rw [dV_apply']
    unfold right
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let le := inf_le_inf_right ((𝟙 X) ⁻¹ᵁ P.inter s) (CechCochains.inter_le_omit W.U t.val j)
    rw [smul_comm ((-1 : ℤ) ^ p), evaluate z.val s t h _ (spliceRight P W lam s t h j)
      (le.trans (covers s (W.face t j) (m := n) (by omega)))]
    change ((-1 : ℤ) ^ j.val) • F.res le (((-1 : ℤ) ^ p) • F.res _ _) = _
    erw [map_zsmul, res_res]
    rfl
  have square (p : ℕ) : (-1 : ℤ) ^ p * (-1 : ℤ) ^ p = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine ⟨H, ?_⟩
  funext i
  obtain ⟨⟨p,q⟩, h⟩ := i
  change p + q = n + 1 at h
  rw [Pi.sub_apply]
  rcases p with _ | p <;> rcases q with _ | q
  · omega
  · obtain rfl : n = q := by omega
    have ne : (⟨(0,n+1), h⟩ : DoubleComplex.Diag (n+1)) ≠ ⟨(n+1,0), by omega⟩ :=
      fun eq => Nat.succ_ne_zero n (congrArg (fun i => i.val.1) eq.symm)
    erw [DoubleComplex.dTot_apply_zero_succ h, Pi.single_eq_same, Pi.single_eq_of_ne ne, sub_zero]
    funext st
    obtain ⟨s,t⟩ := st
    exact (vertical s t h).trans ((balance z s t h).symm.trans (first z.val s t h))
  · obtain rfl : n = p := by omega
    have ne : (⟨(n+1,0), h⟩ : DoubleComplex.Diag (n+1)) ≠ ⟨(0,n+1), by omega⟩ :=
      fun eq => Nat.succ_ne_zero n (congrArg (fun i => i.val.1) eq)
    erw [DoubleComplex.dTot_apply_succ_zero h, Pi.single_eq_of_ne ne, Pi.single_eq_same, zero_sub]
    funext st
    obtain ⟨s,t⟩ := st
    refine (horizontal s t h).trans ?_
    rw [balance z s t h, last, smul_smul, pow_succ, mul_neg_one, mul_neg, square,
      neg_smul, one_smul]
    rfl
  · have ne₁ : (⟨(p+1,q+1), h⟩ : DoubleComplex.Diag (n+1)) ≠ ⟨(0,n+1), by omega⟩ :=
      fun eq => Nat.succ_ne_zero p (congrArg (fun i => i.val.1) eq)
    have ne₂ : (⟨(p+1,q+1), h⟩ : DoubleComplex.Diag (n+1)) ≠ ⟨(n+1,0), by omega⟩ :=
      fun eq => Nat.succ_ne_zero q (congrArg (fun i => i.val.2) eq)
    erw [DoubleComplex.dTot_apply_succ_succ h, Pi.single_eq_of_ne ne₁,
      Pi.single_eq_of_ne ne₂, sub_zero]
    funext st
    obtain ⟨s,t⟩ := st
    change dH (𝟙 X) π P W p (q+1) _ (s,t) +
      ((-1 : ℤ) ^ (p+1)) • dV (𝟙 X) π P W (p+1) q _ (s,t) = 0
    rw [horizontal s t h, vertical s t h, balance z s t h, smul_smul, smul_smul,
      square (p + 1), one_smul, pow_succ, mul_neg_one, mul_neg, square, neg_smul,
      one_smul, neg_add_cancel]

end AlgebraicGeometry.OModulePresheaf.Leray
