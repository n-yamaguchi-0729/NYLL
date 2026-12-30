/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.HomEigenvector
public import Nyll.EtaleCohomology.Frobenius.FixedInclusion
public import Nyll.EtaleCohomology.Frobenius.DisjointWeights
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pointwise weight zero for the space of homomorphisms

Given a nonzero intertwiner, the two endomorphisms have a common
characteristic root over the complex numbers. This computes the
absolute values for a Hom action without a diagonalizability assumption.
-/

public section

open Polynomial Representation Stacks.EtaleCohomology

namespace EtaleCohomology

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private theorem common_root_of_intertwiner [Module ℂ A] [Module ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (F : Module.End ℂ A) (G : Module.End ℂ B) (f : A →ₗ[ℂ] B) (hf : f ≠ 0)
    (h : ∀ x, f (F x) = G (f x)) :
    ∃ w, F.charpoly.IsRoot w ∧ G.charpoly.IsRoot w := by
  classical
  have hn : ¬ IsCoprime F.charpoly G.charpoly :=
    fun hc => hf (eq_zero_of_intertwining_coprime_charpoly F G f h hc)
  rw [← EuclideanDomain.gcd_isUnit_iff, Polynomial.isUnit_iff_degree_eq_zero] at hn
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root _ hn
  exact ⟨w, Polynomial.isRoot_gcd_iff_isRoot_left_right.mp hw⟩

private theorem isRoot_of_smul [Module ℂ A] [FiniteDimensional ℂ A]
    (F : Module.End ℂ A) {z w : ℂ} (hz : z ≠ 0)
    (hw : (z • F).charpoly.IsRoot w) : F.charpoly.IsRoot (w / z) := by
  obtain ⟨x, hx⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 hw).exists_hasEigenvector
  refine (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).1
    (Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_, hx.2⟩)
  rw [Module.End.mem_eigenspace_iff]
  apply smul_right_injective _ hz
  change z • F x = z • (w / z) • x
  rw [smul_smul, mul_div_cancel₀ _ hz]
  exact hx.apply_eq_smul

variable {k : Type*} [Field k] [Module k A] [Module k B]
    [FiniteDimensional k A] [FiniteDimensional k B] (ι : k →+* ℂ)

/-- If two actions have the same positive absolute value at every root,
every root of the conjugation action has absolute value one. -/
theorem norm_eq_one_of_hom_action
    (F : Module.End k A) (G : Module.End k B) (T : Module.End k (A →ₗ[k] B))
    (h : ∀ f, (T f).comp F = G.comp f) {c : ℝ} (hc : 0 < c)
    (hF : ∀ z : ℂ, (F.charpoly.map ι).IsRoot z → ‖z‖ = c)
    (hG : ∀ z : ℂ, (G.charpoly.map ι).IsRoot z → ‖z‖ = c)
    (z : ℂ) (hz : (T.charpoly.map ι).IsRoot z) : ‖z‖ = 1 := by
  let := ι.toAlgebra
  rw [isRoot_charpoly_map_iff_hasEigenvalue_baseChange] at hz
  obtain ⟨u, hu, heu⟩ := exists_intertwiner_of_hom_eigenvalue F G T h hz
  obtain ⟨w, hw, hw'⟩ := common_root_of_intertwiner _ _ u hu heu
  rw [LinearMap.charpoly_baseChange] at hw'
  have hcw := hG w hw'
  have hz' : z ≠ 0 := by
    intro he
    rw [he, zero_smul, LinearMap.charpoly_zero, Polynomial.IsRoot.def, Polynomial.eval_pow,
      Polynomial.eval_X] at hw
    rw [eq_zero_of_pow_eq_zero hw, norm_zero] at hcw
    exact hc.ne hcw
  have ha := isRoot_of_smul _ hz' hw
  rw [LinearMap.charpoly_baseChange] at ha
  have hh := hF _ ha
  rw [norm_div, hcw, div_eq_iff (norm_ne_zero_iff.mpr hz')] at hh
  exact mul_left_cancel₀ hc.ne' (hh.symm.trans (mul_one c).symm)

variable {Γ : Type*} [Group Γ] (ρ : Representation k Γ B)
    (D : Submodule k B) (hd : ∀ g, D ≤ D.comap (ρ g))

/-- The arithmetic action on maps out of a stable subspace has weight
zero if the ambient action is pointwise pure. -/
theorem norm_eq_one_linHom_subrepresentation (g : Γ) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ z : ℂ, ((ρ g).charpoly.map ι).IsRoot z → ‖z‖ = c) (z : ℂ)
    (hz : (((linHom (ρ.subrepresentation D hd) ρ) g).charpoly.map ι).IsRoot z) :
    ‖z‖ = 1 := by
  let τ := ρ.subrepresentation D hd
  refine norm_eq_one_of_hom_action ι (τ g) (ρ g) (linHom τ ρ g) ?_ hc ?_ hρ z hz
  · intro f
    refine LinearMap.ext fun x => ?_
    change ρ g (f (τ g⁻¹ (τ g x))) = ρ g (f x)
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  · intro w hw
    exact hρ w (isRoot_charpoly_map_of_injective ι (j := D.subtype) (fun _ => rfl)
      D.subtype_injective hw)

end EtaleCohomology
