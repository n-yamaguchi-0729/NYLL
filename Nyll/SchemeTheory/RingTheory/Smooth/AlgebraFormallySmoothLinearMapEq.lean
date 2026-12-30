/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Symmetric cocycles over a formally smooth algebra

Represent a pair by its left multiplication operator. The cocycle identity
makes the image closed under composition. Evaluation at the unit recovers
the pair, so a lift through the scalar projection provides a primitive.
-/

universe u v w

/-- Close a commutative associative bilinear product inside the endomorphism
ring. The unit vector distinguishes all the resulting operators. -/
private theorem operatorModel {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (L : V →ₗ[R] Module.End R V) (e : V) (unit : L e = 1)
    (swap : ∀ x y, L x y = L y x)
    (assoc : ∀ x y z, L x (L y z) = L (L x y) z) :
    ∃ E : Subalgebra R (Module.End R V), ∀ f, f ∈ E ↔ L (f e) = f := by
  let E : Subalgebra R (Module.End R V) := {
    carrier := Set.range L
    add_mem' := by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, map_add L x y⟩
    zero_mem' := ⟨0, map_zero L⟩
    one_mem' := ⟨e, unit⟩
    mul_mem' := by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨L x y, LinearMap.ext fun z => (assoc x y z).symm⟩
    algebraMap_mem' := fun r => ⟨r • e, by
      rw [map_smul, unit, Algebra.algebraMap_eq_smul_one]⟩ }
  refine ⟨E, fun f => ⟨?_, fun h => ⟨f e, h⟩⟩⟩
  rintro ⟨x, rfl⟩
  exact congrArg L ((swap x e).trans (congrArg (fun f : Module.End R V => f x) unit))

/-- A normalized symmetric Hochschild cocycle on a formally smooth algebra
is the coboundary of a linear map vanishing at one. -/
public theorem Algebra.FormallySmooth.exists_linearMap_eq_of_symmetric_hochschild_two_cocycle
    (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S] [Algebra.FormallySmooth R S]
    (M : Type w) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (ψ : S →ₗ[R] S →ₗ[R] M)
    (hsymm : ∀ x y, ψ x y = ψ y x)
    (hone : ∀ y, ψ 1 y = 0)
    (hcoc : ∀ x y z, x • ψ y z - ψ (x * y) z + ψ x (y * z) - z • ψ x y = 0) :
    ∃ l : S →ₗ[R] M, l 1 = 0 ∧ ∀ x y, ψ x y = l (x * y) - x • l y - y • l x := by
  let product (a b : S × M) : S × M :=
    (a.1 * b.1, ψ a.1 b.1 + (a.1 • b.2 + b.1 • a.2))
  have swap (a b : S × M) : product a b = product b a := by
    unfold product
    rw [mul_comm a.1, hsymm a.1, add_comm (a.1 • b.2)]
  have add (a b d : S × M) : product (a + b) d = product a d + product b d := by
    apply Prod.ext
    · exact add_mul _ _ _
    · simp only [product, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
        add_smul, smul_add]
      abel
  have scale (r : R) (a b : S × M) : product (r • a) b = r • product a b := by
    apply Prod.ext
    · exact smul_mul_assoc r a.1 b.1
    · simp only [product, Prod.smul_fst, Prod.smul_snd, LinearMap.map_smul₂, smul_assoc,
        smul_add, smul_comm b.1 r]
  let L : (S × M) →ₗ[R] Module.End R (S × M) := LinearMap.mk₂ R product add scale
    (fun x y z => by rw [swap, add, swap y x, swap z x])
    (fun r x y => by rw [swap, scale, swap y x])
  let u : S × M := (1, 0)
  have unit : L u = 1 := by
    apply LinearMap.ext
    intro a
    change product (1, 0) a = a
    simp only [product, hone, one_mul, smul_zero, one_smul, zero_add, add_zero, Prod.mk.eta]
  have assoc (a b d : S × M) : L a (L b d) = L (L a b) d := by
    change product a (product b d) = product (product a b) d
    apply Prod.ext
    · exact (mul_assoc _ _ _).symm
    · simp only [product, smul_add, smul_smul]
      rw [← sub_eq_zero, ← hcoc a.1 b.1 d.1]
      module
  obtain ⟨E, fixed⟩ := operatorModel L u unit swap assoc
  let val : E →ₗ[R] S × M := {
    toFun := fun f => f.val u
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have recover (f : E) : L (val f) = f.val := (fixed _).mp f.property
  have inj : Function.Injective val := fun f g h =>
    Subtype.ext ((recover f).symm.trans ((congrArg L h).trans (recover g)))
  have mult (f g : E) : val (f * g) = product (val f) (val g) := by
    change f.val (val g) = L (val f) (val g)
    rw [recover]
  let : CommRing E := { (inferInstance : Ring E) with
    mul_comm := fun f g => inj ((mult f g).trans ((swap _ _).trans (mult g f).symm)) }
  let π : E →ₐ[R] S := {
    toFun := fun f => (val f).1
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun f g => congrArg Prod.fst (map_add val f g)
    map_mul' := fun f g => congrArg Prod.fst (mult f g)
    commutes' := fun r => by
      change r • (1 : S) = algebraMap R S r
      exact (Algebra.algebraMap_eq_smul_one r).symm }
  have onto : Function.Surjective π := by
    intro x
    have eval : L (x, 0) u = (x, 0) := by
      change product (x, 0) u = _
      rw [swap]
      change L u (x, 0) = _
      exact congrArg (fun f : Module.End R (S × M) => f (x, 0)) unit
    exact ⟨⟨L (x, 0), (fixed _).mpr (congrArg L eval)⟩, congrArg Prod.fst eval⟩
  have nil : IsNilpotent (RingHom.ker π.toRingHom) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro f hf g hg
    change (val f).1 = 0 at hf
    change (val g).1 = 0 at hg
    apply Ideal.mem_bot.mpr
    apply inj
    rw [mult, map_zero]
    simp only [product, hf, hg, zero_mul, map_zero, zero_smul, add_zero]
    rfl
  let j := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R S) π onto nil
  let l := (LinearMap.snd R S M).comp (val.comp j.toLinearMap)
  have coord (x : S) : (val (j x)).1 = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R S) π onto nil x
  refine ⟨l, ?_, fun x y => ?_⟩
  · change (val (j 1)).2 = 0
    exact congrArg (fun f : E => (val f).2) (map_one j)
  · have h := congrArg Prod.snd ((congrArg val (map_mul j x y)).trans (mult (j x) (j y)))
    simp only [product, coord] at h
    change ψ x y = (val (j (x * y))).2 - x • (val (j y)).2 - y • (val (j x)).2
    rw [h]
    abel
