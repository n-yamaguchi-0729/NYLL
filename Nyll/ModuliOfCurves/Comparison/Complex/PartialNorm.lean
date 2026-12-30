/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.SelectedSheets
public import Nyll.ModuliOfCurves.Comparison.Complex.Unbranched
public import Nyll.ModuliOfCurves.Comparison.Complex.AlgebraicGrowth

/-!
# Polynomiality of the product over a path component
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Polynomial

open scoped Topology

namespace ComplexPoint

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable [Algebra ℂ[X] A] [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A]

variable (a : ComplexPoint A)

instance sheetFintype (z : ℂ) : Fintype (Sheets.atPoint coord a z) :=
  ((finite_coord z).subset (fun _ hx => hx.1 : Sheets.atPoint coord a z ⊆ coord ⁻¹' {z})).fintype

/-- A product over just those points of a fiber joined to the chosen point. -/
def partialNorm (b : A) (z : ℂ) : ℂ :=
  ∏ y : Sheets.atPoint coord a z, y.val.eval b

private theorem partialNorm_eq {I : Type*} [Fintype I]
    (e : I → ℂ → ComplexPoint A) (t : ℂ)
    (he : ∀ᶠ z in 𝓝 t, ∃ h : I ≃ Sheets.atPoint coord a z, ∀ i, (h i).val = e i z)
    (b : A) : partialNorm a b =ᶠ[𝓝 t] fun z => ∏ i, (e i z).eval b := by
  filter_upwards [he] with z hz
  obtain ⟨h, hh⟩ := hz
  unfold partialNorm
  exact (Fintype.prod_equiv h (fun i => (e i z).eval b) (fun y => y.val.eval b)
    (fun i => by rw [hh])).symm

theorem continuousAt_partialNorm (b : A) {t : ℂ}
    (ht : IsEvenlyCovered (coord (A := A)) t ((coord (A := A)) ⁻¹' {t})) :
    ContinuousAt (partialNorm a b) t := by
  obtain ⟨I, hi, e, he, hh⟩ := Sheets.enumerate coord a t ht (finite_coord t)
  let := Fintype.ofFinite I
  have h : ContinuousAt (fun z => ∏ i, (e i z).eval b) t :=
    tendsto_finsetProd _ fun i _ => ((continuous_eval b).tendsto _).comp (he i)
  exact h.congr (partialNorm_eq a e t hh b).symm

/-- Holomorphicity of the partial norm at values where the chosen integral
element is a simple root on all sheets. -/
theorem differentiableAt_partialNorm (b : A) {t : ℂ}
    (ht : IsEvenlyCovered (coord (A := A)) t ((coord (A := A)) ⁻¹' {t}))
    (hn : ∀ x : ComplexPoint A, x.coord = t →
      (((minpoly ℂ[X] b).map (evalRingHom t)).derivative).eval (x.eval b) ≠ 0) :
    DifferentiableAt ℂ (partialNorm a b) t := by
  obtain ⟨I, hi, e, he, hh⟩ := Sheets.enumerate coord a t ht (finite_coord t)
  let := Fintype.ofFinite I
  have hc (i : I) : ∀ᶠ z in 𝓝 t, (e i z).coord = z := by
    filter_upwards [hh] with z hz
    obtain ⟨h, eq⟩ := hz
    rw [← eq]
    exact (h i).property.1
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (partialNorm_eq a e t hh b)
  refine DifferentiableAt.fun_finsetProd (f := fun i z => (e i z).eval b) fun i _ => ?_
  apply Plane.differentiableAt_root (minpoly ℂ[X] b)
    ((continuous_eval b).continuousAt.comp (he i)) _ (hn _ (hc i).self_of_nhds)
  filter_upwards [hc i] with z hz
  have h := (e i z).root b
  rw [hz] at h
  exact h

theorem partialNorm_le (b : A) (z : ℂ) :
    ‖partialNorm a b z‖ ≤ Plane.bound (minpoly ℂ[X] b) z ^ Nat.card (Sheets.atPoint coord a z) := by
  unfold partialNorm
  rw [norm_prod, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun y _ => ?_
  apply Plane.norm_le_bound (minpoly.monic (Algebra.IsIntegral.isIntegral b))
  have h := y.val.root b
  rw [y.property.1] at h
  exact h

variable [IsDomain A] [Module.IsTorsionFree ℂ[X] A]

/-- The product over one path component is polynomial in the projection
coordinate on the whole unbranched locus. -/
theorem polynomial_partialNorm (b : A) {s : Set ℂ} (hs : s.Finite)
    (hc : IsCoveringMapOn (coord (A := A)) sᶜ) :
    ∃ P : ℂ[X], ∀ z ∉ s, P.eval z = partialNorm a b z := by
  let S := {t : ℂ | ∃ x : ComplexPoint A, x.coord = t ∧
    (((minpoly ℂ[X] b).map (evalRingHom t)).derivative).eval (x.eval b) = 0}
  have hf : (s ∪ S).Finite := hs.union (finite_critical b)
  obtain ⟨w, hw⟩ := hs.exists_notMem
  let d := Nat.card (Sheets.atPoint coord a w)
  obtain ⟨_, ho⟩ := Plane.bound_growth (minpoly ℂ[X] b) d
  have hd (z : ℂ) (hz : z ∉ s ∪ S) : DifferentiableAt ℂ (partialNorm a b) z :=
    differentiableAt_partialNorm a b (hc z (fun e => hz (Or.inl e)))
      fun x hx h => hz (Or.inr ⟨x, hx, h⟩)
  have hb (z : ℂ) (hz : z ∉ s ∪ S) :
      ‖partialNorm a b z‖ ≤ Plane.bound (minpoly ℂ[X] b) z ^ d := by
    have he : Nat.card (Sheets.atPoint coord a z) = d :=
      Sheets.card_eq coord a hs hc finite_coord (fun e => hz (Or.inl e)) hw
    rw [← he]
    exact partialNorm_le a b z
  obtain ⟨P, hP⟩ := polynomial_of_finite_exceptions hf ((Plane.continuous_bound _).pow d)
    ho _ hd hb
  refine ⟨P, fun z hz => ?_⟩
  have he : P.eval =ᶠ[𝓝[≠] z] partialNorm a b := by
    filter_upwards [nhdsNE_le_cofinite z hf.compl_mem_cofinite] with y hy
    exact hP y hy
  exact tendsto_nhds_unique_of_eventuallyEq
    ((P.continuous.tendsto z).mono_left nhdsWithin_le_nhds)
    ((continuousAt_partialNorm a b (hc z hz)).tendsto.mono_left nhdsWithin_le_nhds) he

end ComplexPoint

end Nyll.ModuliOfCurves.Comparison
