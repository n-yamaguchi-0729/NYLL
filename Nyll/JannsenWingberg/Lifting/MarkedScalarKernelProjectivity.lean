/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.PowerExteriorKernelProjectivity
public import Nyll.JannsenWingberg.FiniteAlgebra.IntertwiningDescent
public import Nyll.JannsenWingberg.FiniteAlgebra.ScalarExteriorPairing
public import Nyll.JannsenWingberg.Lifting.ClassTwoPresentationComparison
public import Nyll.JannsenWingberg.Lifting.ScalarExteriorCoordinate
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic

/-! # Projectivity criterion in the marked second-layer coordinates -/

public section

namespace JannsenWingberg

open scoped commutatorElement MonoidAlgebra

/-- A basis whose two scalar coordinates are the two marked coordinate functionals
gives a basis of the same complement by restricting to all remaining coordinates.
No field assumption or pre-existing basis of the complement is required. -/
theorem free_of_markedScalarBasis
    {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F] {d : ℕ}
    (b : Module.Basis (Fin d) R ((R × R) × F)) (i₀ i₁ : Fin d)
    (hb : ∀ i, (b i).1 = (if i = i₀ then 1 else 0, if i = i₁ then 1 else 0)) :
    Module.Free R F := by
  let I := {i : Fin d // i ≠ i₀ ∧ i ≠ i₁}
  let c : ((R × R) × F) →ₗ[R] R × R :=
    ((LinearMap.proj i₀).prod (LinearMap.proj i₁)).comp b.equivFun.toLinearMap
  have hScalar : c = LinearMap.fst R (R × R) F := by
    apply b.ext
    intro i
    change (b.equivFun (b i) i₀, b.equivFun (b i) i₁) = (b i).1
    exact Prod.ext
      ((b.equivFun_self i i₀).trans (congrArg Prod.fst (hb i)).symm)
      ((b.equivFun_self i i₁).trans (congrArg Prod.snd (hb i)).symm)
  have hCoords (v : (R × R) × F) :
      (b.equivFun v i₀, b.equivFun v i₁) = v.1 :=
    DFunLike.congr_fun hScalar v
  let z : (I → R) → Fin d → R := fun w i =>
    if hi : i ≠ i₀ ∧ i ≠ i₁ then w ⟨i, hi⟩ else 0
  have hz₀ (w : I → R) : z w i₀ = 0 :=
    dite_eq_right (fun hi => hi.1 rfl)
  have hz₁ (w : I → R) : z w i₁ = 0 :=
    dite_eq_right (fun hi => hi.2 rfl)
  have hz (w : I → R) (i : I) : z w i.val = w i := dite_eq_left i.property
  let f : F →ₗ[R] (I → R) :=
    (LinearMap.pi fun i : I =>
      (LinearMap.proj i.val).comp b.equivFun.toLinearMap).comp
        (LinearMap.inr R (R × R) F)
  have hf (x : F) (i : I) : f x i = b.equivFun (0, x) i.val := rfl
  have hzf (x : F) : z (f x) = b.equivFun (0, x) := by
    funext i
    by_cases hi₀ : i = i₀
    · subst i
      exact (hz₀ (f x)).trans (congrArg Prod.fst (hCoords (0, x))).symm
    · by_cases hi₁ : i = i₁
      · subst i
        exact (hz₁ (f x)).trans (congrArg Prod.snd (hCoords (0, x))).symm
      · exact (hz (f x) ⟨i, hi₀, hi₁⟩).trans (hf x ⟨i, hi₀, hi₁⟩)
  have hZero (w : I → R) : (b.equivFun.symm (z w)).1 = 0 := by
    have h := hCoords (b.equivFun.symm (z w))
    rw [b.equivFun.apply_symm_apply] at h
    exact h.symm.trans (Prod.ext (hz₀ w) (hz₁ w))
  let e : F ≃ₗ[R] (I → R) :=
    { toLinearMap := f
      invFun := fun w => (b.equivFun.symm (z w)).2
      left_inv := by
        intro x
        change (b.equivFun.symm (z (f x))).2 = x
        rw [hzf, b.equivFun.symm_apply_apply]
      right_inv := by
        intro w
        funext i
        change b.equivFun (0, (b.equivFun.symm (z w)).2) i.val = w i
        have hInput : ((0 : R × R), (b.equivFun.symm (z w)).2) =
            b.equivFun.symm (z w) := Prod.ext (hZero w).symm rfl
        rw [hInput, b.equivFun.apply_symm_apply]
        exact hz w i }
  exact Module.Free.of_basis ((Pi.basisFun R I).map e.symm)

/-- Vanishing of the two marked power coefficients makes the scalar projection
descend through the original power and commutator map. The same relation and its
finite coordinate chart supply the kernel inclusion, so the scalar map and its
equivariance are constructed rather than assumed. -/
theorem exists_scalarPowerProjection_of_markedClassTwoRelation
    {R G F B : Type*} [CommRing R] [Group G]
    [AddCommGroup F] [Module R F] [AddCommGroup B] [Module R B] {d : ℕ}
    (ρ : Representation R G (R × R)) (σ : Representation R G F)
    (τ : Representation R G B)
    (θ : ((ρ.prod σ).prod (exteriorSquareRepresentation (ρ.prod σ))).IntertwiningMap τ)
    (hθ : Function.Surjective θ)
    (b : Fin d → ((R × R) × F)) (i₀ i₁ : Fin d)
    (hb : ∀ i, (b i).1 = (if i = i₀ then 1 else 0, if i = i₁ then 1 else 0))
    (L : ((Fin d ⊕ {t : Fin d × Fin d // t.1 < t.2}) → R) →ₗ[R]
      (((R × R) × F) × ⋀[R]^2 ((R × R) × F)))
    (hLPow : ∀ i, L (Pi.single (Sum.inl i) 1) = (b i, 0))
    (hLComm : ∀ t : {t : Fin d × Fin d // t.1 < t.2},
      L (Pi.single (Sum.inr t) 1) =
        (0, exteriorPower.ιMulti R 2 ![b t.val.1, b t.val.2]))
    (rel : (Fin d ⊕ {t : Fin d × Fin d // t.1 < t.2}) → R)
    (hKer : LinearMap.ker θ.toLinearMap = Submodule.span R {L rel})
    (h₀ : rel (Sum.inl i₀) = 0) (h₁ : rel (Sum.inl i₁) = 0) :
    ∃ a : τ.IntertwiningMap ρ,
      (∀ s f w, a (θ ((s, f), w)) = s) ∧ Function.Surjective a := by
  let P := {t : Fin d × Fin d // t.1 < t.2}
  let W := (Fin d ⊕ P) → R
  let f : ((ρ.prod σ).prod
      (exteriorSquareRepresentation (ρ.prod σ))).IntertwiningMap ρ :=
    (Representation.IntertwiningMap.fst R ρ σ).comp
      (Representation.IntertwiningMap.fst R (ρ.prod σ)
        (exteriorSquareRepresentation (ρ.prod σ)))
  have hCoordinates : f.toLinearMap.comp L =
      (LinearMap.proj (Sum.inl i₀)).prod (LinearMap.proj (Sum.inl i₁)) := by
    apply (Pi.basisFun R (Fin d ⊕ P)).ext
    intro j
    rw [Pi.basisFun_apply]
    change (L (Pi.single j 1)).1.1 =
      ((Pi.single j 1 : W) (Sum.inl i₀), (Pi.single j 1 : W) (Sum.inl i₁))
    cases j with
    | inl i =>
      rw [hLPow i]
      simpa only [Pi.single_apply, Sum.inl.injEq, eq_comm] using hb i
    | inr t =>
      rw [hLComm t]
      have hZero₀ : (Pi.single (Sum.inr t) (1 : R) : W) (Sum.inl i₀) = 0 :=
        Pi.single_eq_of_ne
          (show (Sum.inl i₀ : Fin d ⊕ P) ≠ Sum.inr t from Sum.inl_ne_inr) (1 : R)
      have hZero₁ : (Pi.single (Sum.inr t) (1 : R) : W) (Sum.inl i₁) = 0 :=
        Pi.single_eq_of_ne
          (show (Sum.inl i₁ : Fin d ⊕ P) ≠ Sum.inr t from Sum.inl_ne_inr) (1 : R)
      exact Prod.ext hZero₀.symm hZero₁.symm
  have hKernel : LinearMap.ker θ.toLinearMap ≤ LinearMap.ker f.toLinearMap := by
    rw [hKer, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact (DFunLike.congr_fun hCoordinates rel).trans (Prod.ext h₀ h₁)
  let aL : B →ₗ[R] R × R :=
    θ.toLinearMap.liftOfSurjective hθ ⟨f.toLinearMap, hKernel⟩
  have hComp : aL.comp θ.toLinearMap = f.toLinearMap := by
    apply LinearMap.ext
    intro v
    exact LinearMap.equivOfSurjective_apply (f := θ.toLinearMap) hθ hKernel
  let a : τ.IntertwiningMap ρ :=
    intertwiningMap_of_surjective_comp
      ((ρ.prod σ).prod (exteriorSquareRepresentation (ρ.prod σ))) τ ρ θ hθ f aL hComp
  have ha : a.toLinearMap = aL :=
    intertwiningMap_of_surjective_comp_toLinearMap
      ((ρ.prod σ).prod (exteriorSquareRepresentation (ρ.prod σ))) τ ρ θ hθ f aL hComp
  have hFactor (s : R × R) (x : F) (w : ⋀[R]^2 ((R × R) × F)) :
      a (θ ((s, x), w)) = s := by
    change a.toLinearMap (θ ((s, x), w)) = s
    rw [ha]
    exact DFunLike.congr_fun hComp ((s, x), w)
  exact ⟨a, hFactor, fun s => ⟨θ ((s, 0), 0), hFactor s 0 0⟩⟩

section Integral

variable (Q : ℕ+) {d : ℕ} {G F C B : Type*} [Group G] [Finite G]
  [AddCommGroup F] [Module (ZMod (Q : ℕ)) F] [Group C] [CommGroup B]
  [Module (ZMod (Q : ℕ)) (Additive B)]

local notation "R" => ZMod (Q : ℕ)
local notation "S" => R × R
local notation "V" => S × F
local notation "P" => Subtype (fun t : Fin d × Fin d => Prod.fst t < Prod.snd t)
local notation "W" => (Fin d ⊕ P) → R

/-- At an odd positive modulus, a unit marked cup coefficient makes the kernel of
the same scalar projection projective. The marked basis itself supplies freeness
of the complement, and the original coordinate relation determines the kernel of
the original equivariant power and commutator map. -/
theorem projective_scalarKernel_of_integralMarkedClassTwoPresentation
    (hQ : Odd (Q : ℕ)) (ρ : Representation R G S) (σ : Representation R G F)
    (τ : Representation R G (Additive B)) [Module.Projective R[G] σ.asModule]
    (θ : ((ρ.prod σ).prod (exteriorSquareRepresentation (ρ.prod σ))).IntertwiningMap τ)
    (hθ : Function.Surjective θ)
    (q : C →* Multiplicative V) (ι : B →* C) (hι : Function.Injective ι)
    (b : Module.Basis (Fin d) R V) (y : Fin d → C) (hy : ∀ i, (q (y i)).toAdd = b i)
    (i₀ i₁ : Fin d) (hi : i₀ < i₁)
    (hb : ∀ i, (b i).1 = (if i = i₀ then 1 else 0, if i = i₁ then 1 else 0))
    (hPow : ∀ x : C, ι (θ ((q x).toAdd, 0)).toMul = x ^ (Q : ℕ))
    (hComm : ∀ x z : C, ι (θ (0, exteriorPower.ιMulti R 2 ![(q x).toAdd,
      (q z).toAdd])).toMul = ⁅x, z⁆)
    (v : W) (e : (W ⧸ Submodule.span R {v}) ≃+ Additive B)
    (hEPow : ∀ i, ι (e (Submodule.Quotient.mk (Pi.single (Sum.inl i) 1))).toMul =
      y i ^ (Q : ℕ))
    (hEComm : ∀ t : P, ι (e (Submodule.Quotient.mk (Pi.single (Sum.inr t) 1))).toMul =
      ⁅y t.val.1, y t.val.2⁆)
    (hCup : IsUnit (v (Sum.inr ⟨(i₀, i₁), hi⟩)))
    (a : τ.IntertwiningMap ρ) (ha : ∀ s f w, a (θ ((s, f), w)) = s) :
    Module.Projective R[G] a.ker.toRepresentation.asModule := by
  let : Module.Free R F := free_of_markedScalarBasis b i₀ i₁ hb
  let moduleV : Module R V := inferInstance
  let : Module R (Additive (Multiplicative V)) := moduleV
  obtain ⟨L, hKer, hL₁, hL₂⟩ :=
    exists_classTwoCanonicalRelation q ι hι b y hy θ.toLinearMap hPow hComm v e hEPow hEComm
  obtain ⟨l, hl⟩ := exists_scalarExteriorSquareEquiv R
  let u : Rˣ := hCup.unit
  have hu :=
    scalarExteriorCoordinate_eq_basisCoordinate i₀ i₁ hi b hb l hl L.toLinearMap hL₁ hL₂ v
  have hUnit : l (exteriorPower.map 2 (LinearMap.fst R S F) (L v).2) = (u : R) :=
    hu.trans hCup.unit_spec.symm
  have h2 : IsUnit (2 : R) :=
    (ZMod.isUnit_iff_coprime 2 (Q : ℕ)).mpr (Nat.coprime_two_left.mpr hQ)
  exact projective_scalarKernel_of_powerExteriorRelation
    ρ σ τ h2 θ hθ (L v) hKer l u hUnit a ha

end Integral

variable {p d : ℕ} [Fact p.Prime] {G F C B : Type*} [Group G] [Finite G]
  [AddCommGroup F] [Module (ZMod p) F] [Group C] [CommGroup B]
  [Module (ZMod p) (Additive B)]

local notation "R" => ZMod p
local notation "S" => R × R
local notation "V" => S × F
local notation "P" => Subtype (fun t : Fin d × Fin d => Prod.fst t < Prod.snd t)
local notation "W" => (Fin d ⊕ P) → R

/-- The nonzero marked scalar cup coefficient suffices for projectivity of the actual
scalar projection kernel. The coordinate presentation compares the basis powers and
commutators with the canonical equivariant map into the central kernel. -/
theorem projective_scalarKernel_of_markedClassTwoPresentation
    (hp : 2 < p) (ρ : Representation R G S) (σ : Representation R G F)
    (τ : Representation R G (Additive B)) [Module.Projective R[G] σ.asModule]
    (θ : ((ρ.prod σ).prod (exteriorSquareRepresentation (ρ.prod σ))).IntertwiningMap τ)
    (hθ : Function.Surjective θ)
    (q : C →* Multiplicative V) (ι : B →* C) (hι : Function.Injective ι)
    (b : Module.Basis (Fin d) R V) (y : Fin d → C) (hy : ∀ i, (q (y i)).toAdd = b i)
    (i₀ i₁ : Fin d) (hi : i₀ < i₁)
    (hb : ∀ i, (b i).1 = (if i = i₀ then 1 else 0, if i = i₁ then 1 else 0))
    (hPow : ∀ x : C, ι (θ ((q x).toAdd, 0)).toMul = x ^ p)
    (hComm : ∀ x z : C, ι (θ (0, exteriorPower.ιMulti R 2 ![(q x).toAdd,
      (q z).toAdd])).toMul = ⁅x, z⁆)
    (v : W) (e : (W ⧸ Submodule.span R {v}) ≃+ Additive B)
    (hEPow : ∀ i, ι (e (Submodule.Quotient.mk (Pi.single (Sum.inl i) 1))).toMul = y i ^ p)
    (hEComm : ∀ t : P, ι (e (Submodule.Quotient.mk (Pi.single (Sum.inr t) 1))).toMul =
      ⁅y t.val.1, y t.val.2⁆)
    (hCup : v (Sum.inr ⟨(i₀, i₁), hi⟩) ≠ 0)
    (a : τ.IntertwiningMap ρ) (ha : ∀ s f w, a (θ ((s, f), w)) = s) :
    Module.Projective R[G] a.ker.toRepresentation.asModule := by
  let : Module R (Additive (Multiplicative V)) := inferInstanceAs (Module R V)
  obtain ⟨L, hKer, hL₁, hL₂⟩ :=
    exists_classTwoCanonicalRelation q ι hι b y hy θ.toLinearMap hPow hComm v e hEPow hEComm
  obtain ⟨l, hl⟩ := exists_scalarExteriorSquareEquiv R
  let u := Units.mk0 (v (Sum.inr ⟨(i₀, i₁), hi⟩)) hCup
  have hu := scalarExteriorCoordinate_eq_basisCoordinate i₀ i₁ hi b hb l hl L.toLinearMap hL₁ hL₂ v
  have h2 : IsUnit (2 : R) := isUnit_iff_ne_zero.mpr (fun h =>
    (not_le_of_gt hp) (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff R p 2).mp h)))
  exact projective_scalarKernel_of_powerExteriorRelation ρ σ τ h2 θ hθ (L v) hKer l u hu a ha

end JannsenWingberg
