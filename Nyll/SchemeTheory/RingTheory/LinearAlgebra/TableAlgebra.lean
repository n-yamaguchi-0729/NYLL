/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.Ring.RingNF
public import StacksFrontier.AlgebraicGeometry.Stacks.Sheaves.FiniteFreeAlgebra.StructureAlgebra

/-!
# Coordinate tables and finite free algebras

A table with no laws represents a bilinear map. Applying a linear map to
its values contracts one index, including when the outer multiplication
uses a different table. For tables defining an algebra we transport the
ring and its distinguished basis from the Stacks finite free algebra.
-/

@[expose] public section

namespace TableAlgebra

noncomputable section

open AlgebraicGeometry.FiniteFreeAlgebra

/-- A unital commutative multiplication law with the unit in position zero. -/
structure Table (R : Type*) [CommRing R] (N : ℕ) where
  /-- Coordinates of products of basis elements. -/
  γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R
  /-- Left action of the unit. -/
  unit (j k) : γ 0 j k = if j = k then 1 else 0
  /-- Symmetry in the input indices. -/
  comm (i j k) : γ i j k = γ j i k
  /-- Contractions of adjacent pairs of factors agree. -/
  assoc (i j l m) : (∑ k, γ i j k * γ k l m) = ∑ k, γ j l k * γ i k m

variable {R : Type*} [CommRing R] {N : ℕ}

section Contractions

local notation "V" => Fin (N + 1) → R

private def pairing (γ : Fin (N + 1) → Fin (N + 1) → V) : V →ₗ[R] V →ₗ[R] V :=
  ∑ i, ∑ j, (LinearMap.proj i : V →ₗ[R] R).smulRight
    ((LinearMap.proj j : V →ₗ[R] R).smulRight (γ i j))

/-- Evaluate a table without imposing symmetry or associativity. -/
def cst (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (x y : Fin (N + 1) → R) :
    Fin (N + 1) → R :=
  fun m => ∑ i, ∑ j, x i * y j * γ i j m

theorem cst_apply (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (x y : Fin (N + 1) → R)
    (m : Fin (N + 1)) : cst γ x y m = ∑ i, ∑ j, x i * y j * γ i j m := rfl

private theorem as_pairing (γ : Fin (N + 1) → Fin (N + 1) → V) (x y : V) :
    cst γ x y = pairing γ x y := by
  funext k
  simp only [pairing, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cst_apply, mul_assoc]

private theorem contract (f : V →ₗ[R] V) (γ : Fin (N + 1) → Fin (N + 1) → V)
    (x y : V) (s : Fin (N + 1)) :
    f (cst γ x y) s = ∑ i, ∑ j, x i * y j * f (γ i j) s := by
  have expansion : cst γ x y = ∑ i, ∑ j, (x i * y j) • γ i j := by
    funext k
    simp only [cst_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [expansion]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem sum3_rot (f : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) :
    ∑ q, ∑ l, ∑ t, f q l t = ∑ l, ∑ t, ∑ q, f q l t :=
  AlgebraicGeometry.FiniteFreeAlgebra.sum_rotate3 f

theorem sum4_rot (f : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) :
    ∑ q, ∑ t, ∑ k, ∑ l, f q t k l = ∑ k, ∑ l, ∑ t, ∑ q, f q t k l := by
  have move : (∑ q, ∑ t, ∑ k, ∑ l, f q t k l) = ∑ q, ∑ k, ∑ l, ∑ t, f q t k l :=
    Finset.sum_congr rfl fun q _ => sum3_rot (f q)
  rw [move, sum3_rot (fun q k l => ∑ t, f q t k l)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem cst_cst_left (γo γi : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R)
    (a b c : Fin (N + 1) → R) (s : Fin (N + 1)) :
    cst γo (cst γi a b) c s = ∑ k, ∑ l, ∑ t, a k * b l * c t * ∑ q, γi k l q * γo q t s := by
  have expand := contract ((pairing γo).flip c) γi a b s
  simp only [LinearMap.flip_apply, ← as_pairing] at expand
  rw [expand]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [cst_apply, Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem cst_cst_right (γo γi : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R)
    (a b c : Fin (N + 1) → R) (s : Fin (N + 1)) :
    cst γo a (cst γi b c) s = ∑ k, ∑ l, ∑ t, a k * b l * c t * ∑ q, γi l t q * γo k q s := by
  have expand := contract (pairing γo a) γi b c s
  simp only [← as_pairing] at expand
  rw [expand, sum3_rot (fun k l t => a k * b l * c t * ∑ q, γi l t q * γo k q s)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
  rw [cst_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem cst_comm_of (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R)
    (hc : ∀ i j k, γ i j k = γ j i k) (a b : Fin (N + 1) → R) : cst γ a b = cst γ b a := by
  funext s
  rw [cst_apply, Finset.sum_comm, cst_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg₂ (· * ·) (mul_comm (a j) (b i)) (hc j i s)

theorem cst_add_left (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (a a' b : Fin (N + 1) → R) :
    cst γ (a + a') b = cst γ a b + cst γ a' b := by
  simp only [as_pairing, map_add, LinearMap.add_apply]

theorem cst_add_right (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (a b b' : Fin (N + 1) → R) :
    cst γ a (b + b') = cst γ a b + cst γ a b' := by
  simp only [as_pairing, map_add]

theorem cst_smul_left (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (z : R)
    (a b : Fin (N + 1) → R) : cst γ (z • a) b = z • cst γ a b := by
  simp only [as_pairing, map_smul, LinearMap.smul_apply]

theorem cst_zero_left (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (b : Fin (N + 1) → R) :
    cst γ 0 b = 0 := by
  rw [as_pairing, map_zero, LinearMap.zero_apply]

theorem cst_single_left (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (i : Fin (N + 1))
    (y : Fin (N + 1) → R) (m : Fin (N + 1)) :
    cst γ (Pi.single i 1) y m = ∑ q, y q * γ i q m := by
  rw [cst_apply, Fintype.sum_eq_single i]
  · exact Finset.sum_congr rfl fun q _ => by rw [Pi.single_eq_same, one_mul]
  · intro j ne
    simp only [Pi.single_eq_of_ne ne, zero_mul, Finset.sum_const_zero]

theorem cst_single_single (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (i j : Fin (N + 1)) :
    cst γ (Pi.single i 1) (Pi.single j 1) = fun m => γ i j m := by
  funext m
  rw [cst_single_left, Fintype.sum_eq_single j]
  · rw [Pi.single_eq_same, one_mul]
  · exact fun k ne => by rw [Pi.single_eq_of_ne ne, zero_mul]

theorem cst_unit_left (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R)
    (h1 : ∀ j k, γ 0 j k = if j = k then 1 else 0) (b : Fin (N + 1) → R) :
    cst γ (Pi.single 0 1) b = b := by
  funext m
  simp only [cst_single_left, h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end Contractions

/-- Reorder the factors on the right of the associativity equation for Stacks. -/
def Table.toStacks (T : Table R N) : AlgebraicGeometry.FiniteFreeAlgebra R (N + 1) where
  coeff := T.γ
  comm := T.comm
  unit_coeff j k := by rw [T.comm j, T.unit]
  assoc i j l m := by
    rw [T.assoc]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Coordinates tagged by the table to which multiplication belongs. -/
structure TAlg (T : Table R N) where
  /-- Entries in the distinguished basis. -/
  coord : Fin (N + 1) → R

namespace TAlg

variable (T : Table R N)

/-- The identification with Stacks keeps the coordinate vector unchanged. -/
def carrier : TAlg T ≃ Carrier T.toStacks :=
  ⟨fun x => x.coord, fun v => ⟨v⟩, fun _ => rfl, fun _ => rfl⟩

/-- Untag the coordinates of a table element. -/
def equiv : TAlg T ≃ (Fin (N + 1) → R) :=
  (carrier T).trans (Carrier.coordLinearEquiv T.toStacks).toEquiv

@[scoped ext] theorem ext {x y : TAlg T} (h : x.coord = y.coord) : x = y :=
  (equiv T).injective h

scoped instance instAddCommGroup : AddCommGroup (TAlg T) := (carrier T).addCommGroup
scoped instance instOne : One (TAlg T) := (carrier T).one
scoped instance instMul : Mul (TAlg T) := (carrier T).mul
scoped instance instCommRing : CommRing (TAlg T) := (carrier T).commRing

/-- Addition and subtraction in the transported ring use pointwise operations. -/
def addEquiv : TAlg T ≃+ (Fin (N + 1) → R) := (equiv T).addEquiv

scoped instance instModule : Module R (TAlg T) := (addEquiv T).module R

/-- The scalar action is defined coordinatewise. -/
def linearEquiv : TAlg T ≃ₗ[R] (Fin (N + 1) → R) := (addEquiv T).linearEquiv R

/-- Identification with the free module underlying the Stacks algebra. -/
def carrierLinear : TAlg T ≃ₗ[R] Carrier T.toStacks :=
  (linearEquiv T).trans (Carrier.coordLinearEquiv T.toStacks).symm

@[scoped simp] theorem linearEquiv_apply (x : TAlg T) : linearEquiv T x = x.coord := rfl
@[scoped simp] theorem linearEquiv_symm_apply (v : Fin (N + 1) → R) : (linearEquiv T).symm v =
  TAlg.mk v :=
  rfl

@[scoped simp] theorem coord_add (x y : TAlg T) : (x + y).coord = x.coord + y.coord := rfl
@[scoped simp] theorem coord_zero : (0 : TAlg T).coord = 0 := rfl
@[scoped simp] theorem coord_neg (x : TAlg T) : (-x).coord = -x.coord := rfl
@[scoped simp] theorem coord_sub (x y : TAlg T) : (x - y).coord = x.coord - y.coord := rfl
@[scoped simp] theorem coord_smul (z : R) (x : TAlg T) : (z • x).coord = z • x.coord := rfl
@[scoped simp] theorem coord_mk (v : Fin (N + 1) → R) : (TAlg.mk v : TAlg T).coord = v := rfl
@[scoped simp] theorem coord_mul (x y : TAlg T) : (x * y).coord = cst T.γ x.coord y.coord := rfl
@[scoped simp] theorem coord_one : (1 : TAlg T).coord = Pi.single 0 1 := rfl

theorem coord_sum {ι : Type*} (s : Finset ι) (f : ι → TAlg T) :
    (∑ i ∈ s, f i).coord = ∑ i ∈ s, (f i).coord := by
  exact map_sum (addEquiv T) f s

theorem mul_comm' (x y : TAlg T) : x * y = y * x := mul_comm x y

theorem mul_assoc' (x y z : TAlg T) : x * y * z = x * (y * z) := mul_assoc x y z

theorem one_mul' (x : TAlg T) : 1 * x = x := one_mul x

theorem smul_mul_assoc' (z : R) (x y : TAlg T) : (z • x) * y = z • (x * y) :=
  ext T (cst_smul_left T.γ z x.coord y.coord)

scoped instance instAlgebra : Algebra R (TAlg T) :=
  Algebra.ofModule (smul_mul_assoc' T) fun z x y =>
    (mul_comm x (z • y)).trans ((smul_mul_assoc' T z y x).trans
      (congrArg (z • ·) (mul_comm y x)))

/-- Pull the distinguished Stacks basis back to the table coordinates. -/
def basis : Module.Basis (Fin (N + 1)) R (TAlg T) :=
  (Carrier.basis T.toStacks).map (carrierLinear T).symm

theorem basis_apply (i : Fin (N + 1)) : basis T i = TAlg.mk (Pi.single i 1) := by
  rw [basis, Module.Basis.map_apply, Carrier.basis_apply]; rfl

theorem coord_basis (i : Fin (N + 1)) : (basis T i).coord = Pi.single i 1 := by
  exact congrArg coord (basis_apply T i)

theorem basis_repr_apply (x : TAlg T) (k : Fin (N + 1)) : (basis T).repr x k = x.coord k := by
  exact Carrier.basis_repr_apply T.toStacks (carrierLinear T x) k

theorem basis_zero : basis T 0 = 1 := by
  exact (basis_apply T 0).trans rfl

theorem basis_mul_basis_coord (i j : Fin (N + 1)) :
    (basis T i * basis T j).coord = fun m => T.γ i j m := by
  rw [basis_apply, basis_apply]
  exact Carrier.basisVector_mul_basisVector (m := T.toStacks) i j

theorem repr_basis_mul_basis (i j k : Fin (N + 1)) :
    (basis T).repr (basis T i * basis T j) k = T.γ i j k := by
  exact (basis_repr_apply T _ k).trans (congrFun (basis_mul_basis_coord T i j) k)

theorem algebraMap_coord (f : R) : (algebraMap R (TAlg T) f).coord = Pi.single 0 f := by
  funext k
  rw [Algebra.algebraMap_eq_smul_one, coord_smul, coord_one, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]

theorem eq_sum_coord_smul_basis (x : TAlg T) : x = ∑ i, x.coord i • basis T i := by
  exact ((basis T).sum_repr x).symm.trans (Finset.sum_congr rfl fun i _ =>
    congrArg (· • basis T i) (basis_repr_apply T x i))

/-- The standard vector as an element of the algebra. -/
def e (i : Fin (N + 1)) : TAlg T :=
  (carrier T).symm (Carrier.basisVector T.toStacks i)

@[scoped simp] theorem coord_e (i : Fin (N + 1)) : (e T i).coord = Pi.single i 1 := rfl

end TAlg

end

end TableAlgebra
