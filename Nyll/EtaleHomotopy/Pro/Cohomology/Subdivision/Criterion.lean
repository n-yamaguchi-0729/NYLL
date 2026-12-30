/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Iteration
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# A homology criterion for small chains

A chain inclusion inducing subdivision on a subcomplex is tested on
maps from a projective object. Subdividing representatives gives
surjectivity. Subdividing a chain whose boundary belongs to the subcomplex
gives injectivity.
-/

@[expose] public section

open CategoryTheory Limits Preadditive HomologicalComplex

universe v s

namespace EtaleHomotopy.Subdivision

variable {C : Type s} [Category.{v} C] [Abelian C] {K L : ChainComplex C ℕ}
  (i : L ⟶ K) [∀ n, Mono (i.f n)] (σ : K ⟶ K) (τ : L ⟶ L)
  (hi : τ ≫ i = i ≫ σ) (R : C) [Projective R]
  (reach : ∀ (n : ℕ) (x : R ⟶ K.X n), ∃ k : ℕ, ∃ y : R ⟶ L.X n,
    y ≫ i.f n = x ≫ (power σ k).f n)

include reach in
private theorem surjective_of_iteration (hσ : Homotopy (𝟙 K) σ) (n : ℕ) :
    Function.Surjective (rightComp R (homologyMap i n)) := by
  intro z
  let c := Projective.factorThru z (K.homologyπ n)
  obtain ⟨k, y, hy⟩ := reach n (c ≫ K.iCycles n)
  let j := (ComplexShape.down ℕ).next n
  have h : y ≫ L.d n j = 0 := by
    apply (cancel_mono (i.f j)).mp
    rw [zero_comp, Category.assoc, ← i.comm, ← Category.assoc, hy,
      Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc, Category.assoc c,
      iCycles_d, comp_zero, zero_comp]
  have e : L.liftCycles y j rfl h ≫ cyclesMap i n = c ≫ cyclesMap (power σ k) n := by
    apply (cancel_mono (K.iCycles n)).mp
    rw [Category.assoc, cyclesMap_i, ← Category.assoc, liftCycles_i, hy,
      Category.assoc, Category.assoc, cyclesMap_i]
  refine ⟨L.liftCycles y j rfl h ≫ L.homologyπ n, ?_⟩
  change (_ ≫ L.homologyπ n) ≫ homologyMap i n = z
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc, e,
    Category.assoc, ← homologyπ_naturality, homologyMap_power σ hσ, Category.comp_id]
  exact Projective.factorThru_comp _ _

private theorem lift_boundary (n : ℕ) (z : R ⟶ K.cycles n)
    (h : z ≫ K.homologyπ n = 0) :
    ∃ x : R ⟶ K.X (n + 1), z = x ≫ K.toCycles (n + 1) n := by
  obtain ⟨B, π, _, x, hx⟩ :=
    (K.comp_homologyπ_eq_zero_iff_up_to_refinements _ n (ChainComplex.prev ℕ n) z).mp h
  refine ⟨Projective.factorThru (𝟙 R) π ≫ x, ?_⟩
  rw [Category.assoc, ← hx, Projective.factorThru_comp_assoc, Category.id_comp]

include reach hi in
private theorem injective_of_iteration (hτ : Homotopy (𝟙 L) τ) (n : ℕ) :
    Function.Injective (rightComp R (homologyMap i n)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  change z ≫ homologyMap i n = 0 at hz
  let c := Projective.factorThru z (L.homologyπ n)
  have hc : c ≫ L.homologyπ n = z := Projective.factorThru_comp _ _
  have h : (c ≫ cyclesMap i n) ≫ K.homologyπ n = 0 := by
    rw [Category.assoc, ← homologyπ_naturality, ← Category.assoc, hc, hz]
  obtain ⟨x, hx⟩ := lift_boundary R n _ h
  obtain ⟨k, y, hy⟩ := reach (n + 1) x
  have e : c ≫ cyclesMap (power τ k) n = y ≫ L.toCycles (n + 1) n := by
    apply (cancel_mono (L.iCycles n)).mp
    apply (cancel_mono (i.f n)).mp
    simp only [Category.assoc, cyclesMap_i_assoc, toCycles_i_assoc]
    rw [← comp_f, power_comm i σ τ hi, comp_f,
      ← cyclesMap_i_assoc, ← Category.assoc, hx, Category.assoc, toCycles_i_assoc,
      ← HomologicalComplex.Hom.comm, ← Category.assoc, ← hy, Category.assoc,
      HomologicalComplex.Hom.comm]
  rw [← hc, ← Category.comp_id (L.homologyπ n), ← homologyMap_power τ hτ k n,
    homologyπ_naturality, ← Category.assoc, e, Category.assoc, toCycles_comp_homologyπ, comp_zero]

include reach hi in
/-- A chain inclusion induces a bijection on the homology tested by any
projective object whose chains eventually enter the subcomplex. -/
theorem bijective_of_iteration (hσ : Homotopy (𝟙 K) σ) (hτ : Homotopy (𝟙 L) τ) (n : ℕ) :
    Function.Bijective (rightComp R (homologyMap i n)) :=
  ⟨injective_of_iteration i σ τ hi R reach hτ n,
    surjective_of_iteration i σ R reach hσ n⟩

end EtaleHomotopy.Subdivision
