/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.SplitIfs
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex

import Mathlib.Data.Fintype.BigOperators
import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwist

/-!
# Two ordered systems of opens

Use the Stacks ordered simplices for each coordinate. A single deletion
identity controls the two square-zero laws independently of the opens.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry

namespace Scheme.OrderedOpenFamily

variable {Z : Scheme.{u}} (𝔄 : Z.OrderedOpenFamily)

private theorem omit_twice {p : ℕ} (s : 𝔄.Idx (p + 2))
    (a : Fin (p + 3)) (b : Fin (p + 2)) :
    𝔄.face (𝔄.face s (a.succAbove b)) (b.predAbove a) = 𝔄.face (𝔄.face s a) b := by
  apply Subtype.ext
  funext i
  exact congrArg s.val (Fin.succAbove_succAbove_succAbove_predAbove a b i)

/-- Lexicographically enumerate the affine rectangles. -/
def prodCover (𝔄 𝔅 : Z.OrderedOpenFamily) (haff : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j))
    (hcov : ⨆ ij : 𝔄.ι × 𝔅.ι, 𝔄.U ij.1 ⊓ 𝔅.U ij.2 = ⊤) : Z.OrderedAffineCover where
  ι := 𝔄.ι ×ₗ 𝔅.ι
  instFintype := inferInstanceAs (Fintype (𝔄.ι × 𝔅.ι))
  instLinearOrder := inferInstance
  U ij := 𝔄.U (ofLex ij).1 ⊓ 𝔅.U (ofLex ij).2
  isAffineOpen ij := haff (ofLex ij).1 (ofLex ij).2
  iSup_eq_top := by
    have onto : Function.Surjective (ofLex : 𝔄.ι ×ₗ 𝔅.ι → 𝔄.ι × 𝔅.ι) :=
      fun ij => ⟨toLex ij, rfl⟩
    exact (onto.iSup_comp (fun ij => 𝔄.U ij.1 ⊓ 𝔅.U ij.2)).trans hcov

end Scheme.OrderedOpenFamily

namespace Scheme.OrderedAffineCover

/-- Apply an open immersion to each chart. -/
def imageFamily {W Z : Scheme.{u}} (K : W.OrderedAffineCover) (f : W ⟶ Z) [IsOpenImmersion f] :
    Z.OrderedOpenFamily :=
  ⟨K.ι, fun i => f ''ᵁ (K.U i)⟩

end Scheme.OrderedAffineCover

namespace OModulePresheaf

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {π : Z ⟶ Spec (.of R)} (F : OModulePresheaf π)
variable (𝔄 𝔅 : Z.OrderedOpenFamily)

namespace BiCech

/-- Sections over intersections indexed by the two ordered open families. -/
abbrev C (p q : ℕ) : Type u := ∀ st : 𝔄.Idx p × 𝔅.Idx q, F.obj (𝔄.inter st.1 ⊓ 𝔅.inter st.2)

/-- Sum the signed maps on the full product of sections along the first axis. -/
def dH (p q : ℕ) : C F 𝔄 𝔅 p q →ₗ[R] C F 𝔄 𝔅 (p + 1) q :=
  ∑ j : Fin (p + 2), ((-1 : ℤ) ^ j.val) • LinearMap.pi fun st : 𝔄.Idx (p + 1) × 𝔅.Idx q =>
    let proj : C F 𝔄 𝔅 p q →ₗ[R] F.obj (𝔄.inter (𝔄.face st.1 j) ⊓ 𝔅.inter st.2) :=
      LinearMap.proj (φ := fun uv : 𝔄.Idx p × 𝔅.Idx q =>
        F.obj (𝔄.inter uv.1 ⊓ 𝔅.inter uv.2)) (𝔄.face st.1 j, st.2)
    (F.res (U := 𝔄.inter st.1 ⊓ 𝔅.inter st.2)
      (U' := 𝔄.inter (𝔄.face st.1 j) ⊓ 𝔅.inter st.2)
      (inf_le_inf_right (𝔅.inter st.2) (CechCochains.inter_le_omit 𝔄.U st.1.val j))) ∘ₗ proj

/-- Sum the signed maps on the full product of sections along the second axis. -/
def dV (p q : ℕ) : C F 𝔄 𝔅 p q →ₗ[R] C F 𝔄 𝔅 p (q + 1) :=
  ∑ j : Fin (q + 2), ((-1 : ℤ) ^ j.val) • LinearMap.pi fun st : 𝔄.Idx p × 𝔅.Idx (q + 1) =>
    let proj : C F 𝔄 𝔅 p q →ₗ[R] F.obj (𝔄.inter st.1 ⊓ 𝔅.inter (𝔅.face st.2 j)) :=
      LinearMap.proj (φ := fun uv : 𝔄.Idx p × 𝔅.Idx q =>
        F.obj (𝔄.inter uv.1 ⊓ 𝔅.inter uv.2)) (st.1, 𝔅.face st.2 j)
    (F.res (U := 𝔄.inter st.1 ⊓ 𝔅.inter st.2)
      (U' := 𝔄.inter st.1 ⊓ 𝔅.inter (𝔅.face st.2 j))
      (inf_le_inf_left (𝔄.inter st.1) (CechCochains.inter_le_omit 𝔅.U st.2.val j))) ∘ₗ proj

theorem dH_apply (p q : ℕ) (c : C F 𝔄 𝔅 p q) (st : 𝔄.Idx (p + 1) × 𝔅.Idx q) :
    dH F 𝔄 𝔅 p q c st = ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      F.res (U := 𝔄.inter st.1 ⊓ 𝔅.inter st.2)
        (U' := 𝔄.inter (𝔄.face st.1 j) ⊓ 𝔅.inter st.2)
        (inf_le_inf_right (𝔅.inter st.2) (CechCochains.inter_le_omit 𝔄.U st.1.val j))
        (c (𝔄.face st.1 j, st.2)) := by
  simp only [dH, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]

theorem dV_apply (p q : ℕ) (c : C F 𝔄 𝔅 p q) (st : 𝔄.Idx p × 𝔅.Idx (q + 1)) :
    dV F 𝔄 𝔅 p q c st = ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      F.res (U := 𝔄.inter st.1 ⊓ 𝔅.inter st.2)
        (U' := 𝔄.inter st.1 ⊓ 𝔅.inter (𝔅.face st.2 j))
        (inf_le_inf_left (𝔄.inter st.1) (CechCochains.inter_le_omit 𝔅.U st.2.val j))
        (c (st.1, 𝔅.face st.2 j)) := by
  simp only [dV, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]

theorem res_left_eq {p q : ℕ} {s s' : 𝔄.Idx p} (heq : s = s') (t : 𝔅.Idx q) (f : C F 𝔄 𝔅 p q)
    {O : Z.Opens} (h : O ≤ 𝔄.inter s ⊓ 𝔅.inter t) (h' : O ≤ 𝔄.inter s' ⊓ 𝔅.inter t) :
    F.res h (f (s, t)) = F.res h' (f (s', t)) := by
  cases heq
  rfl

theorem res_right_eq {p q : ℕ} (s : 𝔄.Idx p) {t t' : 𝔅.Idx q} (heq : t = t') (f : C F 𝔄 𝔅 p q)
    {O : Z.Opens} (h : O ≤ 𝔄.inter s ⊓ 𝔅.inter t) (h' : O ≤ 𝔄.inter s ⊓ 𝔅.inter t') :
    F.res h (f (s, t)) = F.res h' (f (s, t')) := by
  cases heq
  rfl

theorem dH_sq (p q : ℕ) : dH F 𝔄 𝔅 (p + 1) q ∘ₗ dH F 𝔄 𝔅 p q = 0 := by
  refine LinearMap.ext fun c => funext fun ⟨s, t⟩ => ?_
  rw [LinearMap.comp_apply, dH_apply, LinearMap.zero_apply, Pi.zero_apply]
  simp only [dH_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul, F.res_res]
  refine Fin.alternating_sum_two_faces (R := ℤ) _ fun a b => ?_
  exact res_left_eq F 𝔄 𝔅 (𝔄.omit_twice s a b) t c
    (inf_le_inf_right (𝔅.inter t) ((CechCochains.inter_le_omit 𝔄.U s.val (a.succAbove b)).trans
      (CechCochains.inter_le_omit 𝔄.U (𝔄.face s (a.succAbove b)).val (b.predAbove a))))
    (inf_le_inf_right (𝔅.inter t) ((CechCochains.inter_le_omit 𝔄.U s.val a).trans
      (CechCochains.inter_le_omit 𝔄.U (𝔄.face s a).val b)))

theorem dV_sq (p q : ℕ) : dV F 𝔄 𝔅 p (q + 1) ∘ₗ dV F 𝔄 𝔅 p q = 0 := by
  refine LinearMap.ext fun c => funext fun ⟨s, t⟩ => ?_
  rw [LinearMap.comp_apply, dV_apply, LinearMap.zero_apply, Pi.zero_apply]
  simp only [dV_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul, F.res_res]
  refine Fin.alternating_sum_two_faces (R := ℤ) _ fun a b => ?_
  exact res_right_eq F 𝔄 𝔅 s (𝔅.omit_twice t a b) c
    (inf_le_inf_left (𝔄.inter s) ((CechCochains.inter_le_omit 𝔅.U t.val (a.succAbove b)).trans
      (CechCochains.inter_le_omit 𝔅.U (𝔅.face t (a.succAbove b)).val (b.predAbove a))))
    (inf_le_inf_left (𝔄.inter s) ((CechCochains.inter_le_omit 𝔅.U t.val a).trans
      (CechCochains.inter_le_omit 𝔅.U (𝔅.face t a).val b)))

theorem dHV_comm (p q : ℕ) :
    dV F 𝔄 𝔅 (p + 1) q ∘ₗ dH F 𝔄 𝔅 p q = dH F 𝔄 𝔅 p (q + 1) ∘ₗ dV F 𝔄 𝔅 p q := by
  apply LinearMap.ext
  intro c
  funext st
  simp only [LinearMap.comp_apply, dV_apply, dH_apply, map_sum, map_zsmul,
    Finset.smul_sum, F.res_res]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact smul_comm _ _ _

end BiCech

/-- The bounded double complex of sections over the two open families. -/
@[reducible] def biCech : DoubleComplex.Bounded R where
  C := BiCech.C F 𝔄 𝔅
  dH := BiCech.dH F 𝔄 𝔅
  dV := BiCech.dV F 𝔄 𝔅
  dH_sq := BiCech.dH_sq F 𝔄 𝔅
  dV_sq := BiCech.dV_sq F 𝔄 𝔅
  dHV_comm := BiCech.dHV_comm F 𝔄 𝔅
  N := max (Fintype.card 𝔄.ι) (Fintype.card 𝔅.ι)
  hBound _ _ h := by
    constructor
    intro x y
    funext st
    exact h.elim
      (fun hp => ((𝔄.isEmpty_idx_of_card_le (max_le_iff.mp hp).1).false st.1).elim)
      (fun hq => ((𝔅.isEmpty_idx_of_card_le (max_le_iff.mp hq).2).false st.2).elim)

end OModulePresheaf

end AlgebraicGeometry

end
