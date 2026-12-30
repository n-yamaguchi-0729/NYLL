/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.OrderedAffineCoverCechOrdered

/-! # Invariance of ordered Čech cohomology under arbitrary relabeling -/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)

namespace Relabel

variable {K L P : V.OrderedAffineCover} (e : L.ι → K.ι) (h : ∀ i, L.U i ≤ K.U (e i))

include h in
theorem inside {n : ℕ} (t : L.OIdx n) : Stacks.CechKunneth.inter L.U t ≤
  Stacks.CechKunneth.inter K.U (e ∘ t) :=
  iInf_mono fun j => h (t j)

/-- Reindex before imposing any order on the tuples. -/
def pull (n : ℕ) : F.ocochain K n →ₗ[R] F.ocochain L n :=
  LinearMap.pi fun t => F.res (inside e h t) ∘ₗ
    LinearMap.proj (φ := fun u : K.OIdx n => F.obj (Stacks.CechKunneth.inter K.U u)) (e ∘ t)

theorem eval {n : ℕ} (x : F.ocochain K n) (t : L.OIdx n) :
    pull F e h n x t = F.res (inside e h t) (x (e ∘ t)) := rfl

theorem comm (n : ℕ) (x : F.ocochain K n) :
    pull F e h (n + 1) (Stacks.CechKunneth.d F.cechBasePresheaf K.U n x) =
      Stacks.CechKunneth.d F.cechBasePresheaf L.U n (pull F e h n x) := by
  funext t
  erw [eval, od_apply, map_sum, od_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_zsmul, eval, res_res, res_res]
  rfl

/-- Relabel a cochain using its alternating extension. -/
def ordered (n : ℕ) : F.cochain K n →ₗ[R] F.cochain L n :=
  F.ores L n ∘ₗ pull F e h n ∘ₗ F.oext K n

theorem ordered_comm (n : ℕ) (x : F.cochain K n) :
    ordered F e h (n + 1) (F.d K n x) = F.d L n (ordered F e h n x) := by
  exact congrArg (F.ores L (n + 1))
    ((congrArg (pull F e h (n + 1)) (CechCochains.c_chainMap K.U F.cechAb n x)).trans
      (comm F e h n (F.oext K n x)))

private theorem alternate (n : ℕ) (x : F.cochain K n) :
    CechCochains.IsAlternating L.U F.cechAb (pull F e h n (F.oext K n x)) := by
  have a := CechCochains.c_isAlternating K.U F.cechAb n x
  constructor
  · intro t ht
    change pull F e h n (F.oext K n x) t = 0
    have noninj : ¬ Function.Injective (e ∘ t) :=
      fun he => ht (fun _ _ hxy => he (congrArg e hxy))
    exact (congrArg (F.res (inside e h t)) (a.1 (e ∘ t) noninj)).trans (map_zero _)
  · intro t i j hij
    let σ := Equiv.swap i j
    have src : F.oext K n x (e ∘ (t ∘ σ)) =
        -F.res (CechCochains.inter_comp_perm (X := TopCat.of V) K.U (e ∘ t) σ).le
          (F.oext K n x (e ∘ t)) := a.2 (e ∘ t) i j hij
    change pull F e h n (F.oext K n x) (t ∘ σ) =
      -F.res (CechCochains.inter_comp_perm (X := TopCat.of V) L.U t σ).le
        (pull F e h n (F.oext K n x) t)
    erw [eval, src, map_neg, eval, res_res, res_res]
    rfl

theorem compose (g : P.ι → L.ι) (k : ∀ i, P.U i ≤ L.U (g i)) (n : ℕ) (x : F.cochain K n) :
    ordered F g k n (ordered F e h n x) =
      ordered F (e ∘ g) (fun i => (k i).trans (h (g i))) n x := by
  change F.ores P n (pull F g k n (F.oext L n (ordered F e h n x))) = _
  refine (congrArg (fun y => F.ores P n (pull F g k n y))
    (CechCochains.c_pi_of_isAlternating L.U F.cechAb n _ (alternate F e h n x))).trans ?_
  funext s
  simp only [ordered, LinearMap.comp_apply, ores_apply, eval, res_res]
  rfl

theorem cancel (g : K.ι → L.ι) (k : ∀ i, K.U i ≤ L.U (g i))
    (inv : e ∘ g = id) (n : ℕ) (x : F.cochain K n) :
    ordered F g k n (ordered F e h n x) = x := by
  rw [compose]
  have same (f : K.ι → K.ι) (hf : ∀ i, K.U i ≤ K.U (f i)) (eq : f = id) :
      ordered F f hf n x = x := by
    subst f
    funext s
    exact (F.res_refl_apply (K.inter s) (F.oext K n x s.val)).trans
      (CechCochains.c_on_ord K.U F.cechAb x s)
  exact same (e ∘ g) (fun i => (k i).trans (h (g i))) inv

end Relabel

/-- An arbitrary permutation of labels acts through the alternating comparison of Stacks 01FJ. -/
theorem cechEquiv_of_relabel (K L : V.OrderedAffineCover) (e : K.ι ≃ L.ι)
    (h : ∀ i, L.U (e i) = K.U i) :
    Nonempty (F.H0 K ≃ₗ[R] F.H0 L) ∧ ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] F.HSucc L i) := by
  have right (i : K.ι) : K.U i ≤ L.U (e i) := (h i).ge
  have left (j : L.ι) : L.U j ≤ K.U (e.symm j) :=
    ((congrArg L.U (e.apply_symm_apply j).symm).trans (h (e.symm j))).le
  let iso (n : ℕ) : F.cochain K n ≃ₗ[R] F.cochain L n :=
    { Relabel.ordered F e.symm left n with
      invFun := Relabel.ordered F e right n
      left_inv := Relabel.cancel F e.symm left e right (funext e.symm_apply_apply) n
      right_inv := Relabel.cancel F e right e.symm left (funext e.apply_symm_apply) n }
  have compat (n : ℕ) (z : F.cochain K n) :
      iso (n + 1) (F.d K n z) = F.d L n (iso n z) := Relabel.ordered_comm F e.symm left n z
  exact ⟨⟨LinearEquiv.cochainKernelEquiv (F.d K) (F.d L) iso compat 0⟩,
    fun n => ⟨LinearEquiv.cochainQuotientEquiv (F.d K) (F.d L) iso compat n⟩⟩

end AlgebraicGeometry.OModulePresheaf
