/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.SheafEulerPolynomialTwistTensorPowEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.TwistEulerDifferenceSupport

/-! # Degree bound from sections with no common zero on the support -/

@[expose] public noncomputable section

open Polynomial CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.OModulePresheaf

namespace EulerBounds

variable {V : Scheme.{u}} {L : V.Modules} {r : ℕ} (s : Fin r → (𝟙_ V.Modules ⟶ L))

/-- Every point has a nonvanishing section from the selected family. -/
def covered (Z : Closeds V) (d : ℕ) : Prop :=
  ∃ J : Finset (Fin r), J.card = d ∧
    ∀ x ∈ (Z : Set V), ∃ i ∈ J, x ∉ (Scheme.Modules.zeroSchemeIdeal (s i)).support

theorem sections {k : Type u} [Field k] (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (hL : Scheme.Modules.IsInvertible L) :
    ∀ Y (G : OModulePresheaf π), G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y →
      ∀ d, covered s Y d → values K L G ∈ sequences d := by
  refine devissage π K L hL (covered s) ?_ ?_
  · rintro Y Z d h ⟨J, size, cover⟩
    exact ⟨J, size, fun x hx => cover x (h hx)⟩
  · rintro Z ⟨x, hx⟩ integral ih d ⟨J, rfl, cover⟩
    obtain ⟨i, hi, good⟩ := cover x hx
    obtain ⟨W, F, w, vanishes, fc, fq, fs, diff⟩ :=
      exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_of_not_subset_support_zeroSchemeIdeal
        π K L hL.exists_trivialization (s i) Z ⟨x, hx⟩ integral (fun h => good (h hx))
    have smaller : covered s W (J.erase i).card := by
      refine ⟨J.erase i, rfl, fun y hy => ?_⟩
      obtain ⟨j, hj, nz⟩ := cover y (w.le hy)
      exact ⟨j, Finset.mem_erase.mpr ⟨fun eq => nz (eq.symm ▸ vanishes hy), hj⟩, nz⟩
    have size : J.card = (J.erase i).card + 1 :=
      (Finset.card_erase_add_one hi).symm
    rw [size]
    apply primitive
    exact (congrArg (fun f => f ∈ sequences (J.erase i).card) (funext diff)).mpr
      (shift (ih W w F fc fq fs _ smaller))

end EulerBounds

theorem
  degree_lt_of_forall_eulerChar_twist_tensorPow_eq_of_inter_iInter_support_zeroSchemeIdeal_eq_empty
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    {r : ℕ} (s : Fin r → (𝟙_ V.Modules ⟶ L))
    (G : OModulePresheaf π) (hc : G.IsCoherent) (hq : G.IsQuasicoherent)
    (Y : Closeds V) (hY : G.SupportedIn Y)
    (hs : (Y : Set V) ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) = ∅)
    (p : Polynomial ℚ)
    (hp : ∀ n : ℕ, ((G.twist (L.tensorPow n)).eulerChar K : ℚ) = p.eval (n : ℚ)) :
    p.degree < r := by
  have cover : EulerBounds.covered s Y r := by
    refine ⟨Finset.univ, (Finset.card_univ).trans (Fintype.card_fin r), fun x hx => ?_⟩
    by_contra! common
    have mem : x ∈ (Y : Set V) ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) :=
      ⟨hx, Set.mem_iInter.mpr fun i => common i (Finset.mem_univ i)⟩
    rw [hs] at mem
    exact mem
  obtain ⟨q, bound, ev⟩ := EulerBounds.sections s π K ⟨hL⟩ Y G hc hq hY r cover
  have unique : p = q := Polynomial.eq_of_infinite_eval_eq p q
    ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
      (by rintro _ ⟨n, rfl⟩; exact (hp n).symm.trans (ev n)))
  exact unique.symm ▸ bound

end AlgebraicGeometry.OModulePresheaf
