/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationComponents
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Cover

/-!
# The realization of the boundary of a simplex

The faces cover the realized boundary. The realization map into the
ambient simplex has image precisely the points with some zero weight,
and its domain is compact.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Convexity SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy.Cell

open Subdivision

/-- The realization of the standard simplex. -/
abbrev ambient (n : ℕ) : TopCat.{u} := |(Δ[n] : SSet.{u})|

/-- The realization of the simplicial boundary. -/
abbrev shell (n : ℕ) : TopCat.{u} := |(∂Δ[n] : SSet.{u})|

/-- The inclusion of the realized boundary. -/
abbrev inclusion (n : ℕ) : shell.{u} n ⟶ ambient n := SSet.toTop.map (∂Δ[n]).ι

/-- Barycentric coordinates on the realization of the standard simplex. -/
abbrev coords (n : ℕ) : ambient.{u} n ≃ₜ Simplex n := SimplexCategory.toTopHomeo ⦋n⦌

variable {m n : ℕ}

/-- The face in the realization of the boundary opposite vertex `i`. -/
abbrev facet (i : Fin (n + 2)) : ambient.{u} n ⟶ shell (n + 1) :=
  SSet.toTop.map (SSet.boundary.ι i)

/-- Barycentric coordinates are natural for simplicial operators. -/
theorem coords_map (f : ⦋m⦌ ⟶ ⦋n⦌) (x : ambient.{u} m) :
    coords n (SSet.toTop.map (stdSimplex.map f) x) = StdSimplex.map f (coords m x) :=
  SimplexCategory.toTopHomeo_naturality_apply f x

/-- A face inclusion inserts a zero barycentric coordinate. -/
theorem coords_facet (i : Fin (n + 2)) (x : ambient.{u} n) :
    coords (n + 1) (inclusion (n + 1) (facet i x)) =
      StdSimplex.map i.succAbove (coords n x) := by
  have e : facet.{u} i ≫ inclusion (n + 1) = SSet.toTop.map (stdSimplex.δ i) := by
    rw [facet, inclusion, ← SSet.toTop.map_comp, SSet.boundary.ι_ι]
  exact (congrArg (coords _) (ConcreteCategory.congr_hom e x)).trans
    (coords_map (SimplexCategory.δ i) x)

private theorem missing (σ : (Δ[m] : SSet.{u}) ⟶ ∂Δ[n]) (f : ⦋m⦌ ⟶ ⦋n⦌)
    (hf : σ ≫ (∂Δ[n]).ι = stdSimplex.map f) :
    ∃ i : Fin (n + 1), ∀ j, f j ≠ i := by
  have h : SSet.yonedaEquiv (σ ≫ (∂Δ[n]).ι) ∈ (∂Δ[n]).obj _ :=
    (SSet.yonedaEquiv σ).property
  rw [hf, SSet.yonedaEquiv_map] at h
  change ¬ Function.Surjective f at h
  exact not_forall.mp h |>.imp fun _ hi j hj ↦ hi ⟨j, hj⟩

/-- The boundary of the zero-simplex has empty realization. -/
theorem empty_shell_zero : IsEmpty (shell.{u} 0) := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨⟨m⟩, σ, _, _⟩ := exists_simplex_realization _ p
  obtain ⟨f, hf⟩ := stdSimplex.map_surjective (σ ≫ (∂Δ[0]).ι)
  obtain ⟨i, hi⟩ := missing σ f hf.symm
  exact hi 0 (Subsingleton.elim (α := Fin 1) _ _)

/-- Every point of a positive-dimensional simplex boundary comes from a face. -/
theorem exists_facet (p : shell.{u} (n + 1)) :
    ∃ (i : Fin (n + 2)) (x : ambient n), facet i x = p := by
  obtain ⟨⟨m⟩, σ, x, rfl⟩ := exists_simplex_realization _ p
  obtain ⟨f, hf⟩ := stdSimplex.map_surjective (σ ≫ (∂Δ[n + 1]).ι)
  obtain ⟨i, hi⟩ := missing σ f hf.symm
  let g := SimplexCategory.factor_δ f i
  have e : stdSimplex.map g ≫ SSet.boundary.ι i = σ := by
    apply (cancel_mono (∂Δ[n + 1]).ι).mp
    rw [Category.assoc, SSet.boundary.ι_ι]
    change stdSimplex.map g ≫ stdSimplex.map (SimplexCategory.δ i) = _
    rw [← stdSimplex.map_comp, SimplexCategory.factor_δ_spec f i hi, hf]
  refine ⟨i, SSet.toTop.map (stdSimplex.map g) x, ?_⟩
  exact ConcreteCategory.congr_hom
    ((SSet.toTop.map_comp _ _).symm.trans (SSet.toTop.congr_map e)) x

/-- The image of an affine face consists precisely of simplices with
a zero at its missing coordinate. -/
theorem mem_face_iff {k : ℕ} (i : Fin (k + 1)) (x : StdSimplex ℝ (Fin (k + 1))) :
    x ∈ Set.range (StdSimplex.map (R := ℝ) i.succAbove) ↔ x.weights i = 0 := by
  rw [StdSimplex.mem_range_map_iff, Fin.range_succAbove]
  constructor
  · exact fun h ↦ h i (fun hi ↦ hi rfl)
  · intro h j hj
    have e : j = i := not_not.mp hj
    exact e.symm ▸ h

/-- The boundary of the standard simplex in barycentric coordinates. -/
def rim (n : ℕ) : Set (Simplex n) := {x | ∃ i, x.weights i = 0}

/-- The image of the realized boundary in barycentric coordinates. -/
theorem range_inclusion (n : ℕ) :
    Set.range (inclusion.{u} n) = (coords n) ⁻¹' rim n := by
  ext p
  cases n with
  | zero =>
    refine ⟨fun ⟨x, _⟩ ↦ (empty_shell_zero.false x).elim, ?_⟩
    rintro ⟨i, hi⟩
    obtain ⟨z, _⟩ := (mem_face_iff i _).mpr hi
    obtain ⟨j⟩ := z.nonempty
    exact Fin.elim0 j
  | succ n =>
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨i, y, rfl⟩ := exists_facet x
      exact ⟨i, (mem_face_iff i _).mp ⟨coords _ y, (coords_facet i y).symm⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨y, hy⟩ := (mem_face_iff i _).mpr hi
      refine ⟨facet i ((coords n).symm y), (coords _).injective ?_⟩
      rw [coords_facet, Homeomorph.apply_symm_apply, hy]

/-- The realized boundary is compact as a finite union of compact faces. -/
theorem compact_shell (n : ℕ) : CompactSpace (shell.{u} n) := by
  cases n with
  | zero =>
    have := empty_shell_zero.{u}
    infer_instance
  | succ n =>
    have : CompactSpace (ambient.{u} n) := (coords n).symm.compactSpace
    have e : Set.univ = ⋃ i : Fin (n + 2), Set.range (facet.{u} i) := by
      exact (Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.mpr (exists_facet p)).symm
    exact ⟨e.symm ▸ isCompact_iUnion fun i ↦ isCompact_range (facet i).hom.continuous⟩

end EtaleHomotopy.Cell
