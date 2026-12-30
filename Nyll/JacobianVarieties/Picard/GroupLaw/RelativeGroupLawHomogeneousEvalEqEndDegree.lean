/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Geometry.Torsion.Degree
public import Nyll.SchemeTheory.RingTheory.Polynomial.AddCommGroupMvPolynomialTotalDegreeLeEvalEq

/-! # Homogeneous polynomial expression for the degree of an endomorphism -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

/-- The doubling map is finite flat in every characteristic. A nonfinite endomorphism
remains nonfinite after doubling since finiteness cancels a separated right factor. -/
theorem endDegree_double {K : Type u} [Field K] [IsAlgClosed K] {A : Scheme.{u}}
    (f : A ⟶ Spec (.of K)) (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle K f) (g : ℕ) [SmoothOfRelativeDimension g f]
    (β : SchemeHomOver f f)
    (law : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
        L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β)) :
    L.endDegree (L.mul f β β) = L.endDegree β * 2 ^ (2 * g) := by
  have : IsProper f := hA.proper
  have : IsIntegral A := hA.isIntegral_of_field
  let d := L.nsmul f 2 idPoint
  obtain ⟨fin, flat⟩ := isFinite_and_flat_schemeNsmul_of_ne_zero L hc hA 2 (by decide)
  have : IsFinite d.val := fin
  have : Flat d.val := flat
  have twice : L.mul f β β = NeronModelInfra.schemeHomOverComp β d := by
    let : CommGroup (SchemeHomOver f f) := L.pointCommGroup hc f
    change β * β = _
    rw [← sq]
    exact Subtype.ext (L.nsmul_point_coe 2 β)
  rw [twice]
  by_cases finite : IsFinite β.val
  · have : Flat β.val := AbelianSchemePropertyBundle.flat_of_isFinite K hA β
    exact (endDegree_schemeHomOverComp_of_isFinite_of_flat K f L β d).trans
      (congrArg (L.endDegree β * ·) (endDegree_nsmul_idPoint_eq_pow K f L hc hA g 2 (by decide)))
  · have zero : L.endDegree β = 0 := L.endDegree_of_not_isFinite β
      (fun kernel => finite (isFinite_of_isFinite_endKerStr K f L β law))
    rw [zero, zero_mul]
    apply L.endDegree_of_not_isFinite
    intro kernel
    have composed : IsFinite (β.val ≫ d.val) :=
      isFinite_of_isFinite_endKerStr K f L (NeronModelInfra.schemeHomOverComp β d) (by
        intro T t x y
        rw [← NeronModelInfra.schemeHomOverComp_assoc, ← NeronModelInfra.schemeHomOverComp_assoc,
          ← NeronModelInfra.schemeHomOverComp_assoc, law]
        exact L.pointEval_nsmul_mul hc 2 t _ _)
    exact finite (IsFinite.of_comp β.val d.val)

/-- Interpolate on the coefficient lattice, then test homogeneity by doubling. -/
theorem exists_isHomogeneous_eval_eq_endDegree_of_abelianSchemePropertyBundle
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {ι : Type*} [Fintype ι] (α : ι → SchemeHomOver f f)
    (hα : ∀ (i : ι) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) (α i) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (α i)) (NeronModelInfra.schemeHomOverComp y (α
          i))) :
    ∃ P : MvPolynomial ι ℚ, P.IsHomogeneous (2 * g) ∧
      ∀ n : ι → ℤ,
        ((L.endDegree (let _ : CommGroup (SchemeHomOver f f) := L.pointCommGroup hc f; ∏ i, α i ^ n
          i) : ℕ) : ℚ) =
          MvPolynomial.eval (fun i => (n i : ℚ)) P := by
  classical
  let : CommGroup (SchemeHomOver f f) := L.pointCommGroup hc f
  let combine (c : ι → ℤ) := ∏ i, α i ^ c i
  let value (c : ι → ℤ) : ℚ := L.endDegree (combine c)
  have preserves (c : ι → ℤ) {T : Scheme.{u}} (t : T ⟶ Spec (.of K))
      (x y : SchemeHomOver t f) :
      NeronModelInfra.schemeHomOverComp (L.mul t x y) (combine c) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (combine c))
          (NeronModelInfra.schemeHomOverComp y (combine c)) := by
    let : CommGroup (SchemeHomOver t f) := L.pointCommGroup hc t
    have h (i : ι) : L.pointEvalHom (L.mul t x y) (α i) =
        L.pointEvalHom x (α i) * L.pointEvalHom y (α i) := hα i t x y
    change L.pointEvalHom (L.mul t x y) (combine c) =
      L.pointEvalHom x (combine c) * L.pointEvalHom y (combine c)
    simp only [combine, map_prod, map_zpow, h, mul_zpow, Finset.prod_mul_distrib]
  have ray (x y : ι → ℤ) (n : ℤ) : combine (n • x + y) = combine x ^ n * combine y := by
    dsimp only [combine]
    rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, zpow_add, Int.cast_id,
      _root_.mul_comm n, zpow_mul]
  let basis (i : ι) : ι → ℤ := Pi.single i 1
  obtain ⟨P, _, eval⟩ :=
    AddCommGroup.exists_mvPolynomial_totalDegree_le_eval_eq_of_forall_exists_polynomial_zsmul_add
      value (2 * g) (fun x y => by
        obtain ⟨p, bound, hp⟩ :=
          exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle K f L hc hA g
            (combine x) (combine y) (preserves x) (preserves y)
        refine ⟨p, bound, fun n => ?_⟩
        dsimp only [value]
        rw [ray]
        exact hp n) basis
  have values (c : ι → ℤ) : MvPolynomial.eval (fun i => (c i : ℚ)) P = value c := by
    refine (eval c).trans (congrArg value ?_)
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · dsimp only [basis]
      rw [Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, _root_.mul_one, Int.cast_id]
    · intro i _ ne
      dsimp only [basis]
      rw [Pi.smul_apply, Pi.single_eq_of_ne ne.symm, smul_zero]
    · exact fun miss => (miss (Finset.mem_univ _)).elim
  refine ⟨P, MvPolynomial.isHomogeneous_of_eval_double P _ ?_, fun n => (values n).symm⟩
  intro c
  rw [values, values]
  have twice : combine (fun i => 2 * c i) = L.mul f (combine c) (combine c) := by
    change _ = combine c * combine c
    simp only [combine, two_mul, zpow_add, Finset.prod_mul_distrib]
  dsimp only [value]
  rw [twice, endDegree_double f L hc hA g _ (preserves c), Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, _root_.mul_comm]

end GoodReductionJacobian.RelativeGroupLaw
