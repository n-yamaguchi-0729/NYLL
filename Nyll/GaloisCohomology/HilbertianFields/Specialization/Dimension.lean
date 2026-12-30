/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Product
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Criteria

/-!
# Reduction of Hilbert irreducibility to one parameter

Start with a Hilbert point in one coordinate. Repeated products of its
ultrafilter give simultaneous Hilbert points in every finite dimension.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

universe u

variable {K : Type*} [Field K] {I : Type u} {D : Ultrafilter I}

/-- Relabel the coordinates of a Hilbert point by an equivalence. -/
theorem IsHilbertPoint.reindex {E ι κ : Type*} [Field E] [Algebra K E] {x : ι → E}
    (hx : IsHilbertPoint K x) (e : κ ≃ ι) : IsHilbertPoint K (x ∘ e) := by
  refine ⟨hx.independent.comp e e.injective, ?_⟩
  rw [e.surjective.range_comp]
  exact hx.mem

/-- A transcendental coordinate in an ultrapower forces the field to be infinite. -/
theorem infinite_of_independent_germ {ι : Type*} [Nonempty ι] {x : I → ι → K}
    (hx : AlgebraicIndependent K (germTuple D x)) : Infinite K := by
  classical
  refine ⟨fun hf => ?_⟩
  let := Fintype.ofFinite K
  obtain ⟨i⟩ := ‹Nonempty ι›
  let q := ∏ b : K, (MvPolynomial.X i - MvPolynomial.C b)
  have hn : q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun b _ hb => ?_
    have h := congrArg (MvPolynomial.eval (fun _ : ι => b + 1)) hb
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, add_sub_cancel_left,
      map_zero, one_ne_zero] at h
  obtain ⟨j, hj⟩ := ((algebraicIndependent_germTuple_iff D x).mp hx q hn).exists
  unfold q at hj
  rw [map_prod, Finset.prod_ne_zero_iff] at hj
  exact hj (x j i) (Finset.mem_univ _) (by
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self])

/-- Form simultaneous Hilbert points, allowing different sets of
parameters in the individual coordinates. -/
theorem exists_hilbertPoint_fin {R : Type*} {n : ℕ} {f : Fin n → R → K}
    {x : I → Unit → R}
    (h : ∀ i, ∃ D : Ultrafilter I, IsHilbertPoint K (germTuple D (fun j => f i ∘ x j))) :
    ∃ (J : Type u) (U : Ultrafilter J) (a : J → Fin n → R),
      IsHilbertPoint K (germTuple U (fun j i => f i (a j i))) := by
  induction n with
  | zero =>
    let U : Ultrafilter (ULift.{u} Unit) := pure ⟨()⟩
    refine ⟨_, U, fun _ => Fin.elim0, algebraicIndependent_empty_type, ?_⟩
    intro b _
    induction b using Germ.inductionOn with
    | _ g =>
      have he : (↑g : Germ U.toFilter K) = algebraMap K (Germ U.toFilter K) (g ⟨()⟩) :=
        Germ.coe_eq.mpr (Eventually.of_forall fun i => congrArg g (Subsingleton.elim i _))
      rw [he]
      exact IntermediateField.algebraMap_mem _ _
  | succ n ih =>
    let e : Fin (n + 1) ≃ Fin n ⊕ Unit :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finOneEquiv)
    let g (i : Fin n) := f (e.symm (.inl i))
    let k := e.symm (.inr ())
    obtain ⟨J, U, a, ha⟩ := ih (f := g) (fun i => h (e.symm (.inl i)))
    obtain ⟨D, hx⟩ := h k
    have : Infinite K := infinite_of_independent_germ hx.independent
    let z (p : J × I) := Sum.elim (a p.1) (x p.2) ∘ e
    refine ⟨_, iteratedFilter U D, z, ?_⟩
    have ht := (hx.product ha).reindex e
    convert ht using 1
    funext i
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun p => ?_
    change f i (Sum.elim (a p.1) (x p.2) (e i)) =
      Sum.elim (fun l => g l (a p.1 l)) (f k ∘ x p.2) (e i)
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    rw [e.apply_symm_apply]
    cases j <;> rfl

/-- Univariate choices of specializations may be combined independently
even when the allowed subsets differ from coordinate to coordinate. -/
theorem exists_hilbertPoint_pi {R ι : Type*} {f : ι → R → K} [Finite ι]
    {x : I → Unit → R}
    (h : ∀ i, ∃ D : Ultrafilter I, IsHilbertPoint K (germTuple D (fun j => f i ∘ x j))) :
    ∃ (J : Type u) (U : Ultrafilter J) (a : J → ι → R),
      IsHilbertPoint K (germTuple U (fun j i => f i (a j i))) := by
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  obtain ⟨J, U, a, ha⟩ :=
    exists_hilbertPoint_fin (x := x) (f := f ∘ e.symm) (fun i => h (e.symm i))
  refine ⟨J, U, fun j => a j ∘ e, ?_⟩
  convert ha.reindex e using 1
  funext i
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun j => by simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- The same parameter restriction is possible for every finite index type. -/
theorem IsHilbertPoint.finite {R ι : Type*} {f : R → K} {x : I → Unit → R}
    (hx : IsHilbertPoint K (germTuple D (fun i => f ∘ x i))) [Finite ι] :
    ∃ (J : Type u) (U : Ultrafilter J) (a : J → ι → R),
      IsHilbertPoint K (germTuple U (fun j => f ∘ a j)) :=
  exists_hilbertPoint_pi (x := x) (f := fun _ => f) (fun _ => ⟨D, hx⟩)

/-- A single Hilbert point in one parameter suffices. -/
theorem isHilbertian_of_one_parameter {x : I → Unit → K}
    (hx : IsHilbertPoint K (germTuple D x)) : IsHilbertian K := by
  intro ι _ s q hq hs
  obtain ⟨J, U, a, ha⟩ := IsHilbertPoint.finite (ι := ι) (x := x) (f := id) hx
  obtain ⟨j, hj⟩ := (ha.eventually_mem_hilbertSet s q hq hs).exists
  exact ⟨a j, hj⟩

/-- Hilbertianity can be tested in the affine line alone. -/
theorem isHilbertian_iff_one_parameter :
    IsHilbertian K ↔ (hilbertFilter K Unit).NeBot := by
  refine ⟨fun h => isHilbertian_iff_neBot.mp h Unit, fun h => ?_⟩
  obtain ⟨D, hD⟩ := Filter.exists_ultrafilter_le (hilbertFilter K Unit)
  exact isHilbertian_of_one_parameter (D := D) (x := id)
    (isHilbertPoint_iff_tendsto.mpr (tendsto_id.mono_right hD))

end HilbertianFields
