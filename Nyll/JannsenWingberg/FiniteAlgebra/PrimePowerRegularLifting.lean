/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.PrimePowerRemainderLifting
public import Nyll.GaloisCohomology.GroupTheory.PrimePowerIdempotentLift
public import Mathlib.RepresentationTheory.Equiv
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Algebra.Module.NatInt

/-! # Lifting the actual regular generators over a cyclic prime-power coefficient -/

public section

open scoped MonoidAlgebra

namespace Representation

noncomputable section


/-- Literal coefficient reduction on the native free representation over the
original prime-power ring. It uses the existing group-algebra reduction on
each original free coordinate. -/
@[expose] noncomputable def primePowerFreeReduction {p s : ℕ} (hs : 0 < s)
    (G : Type*) (ι : Type*) [Group G] :
    (ι →₀ (ZMod (p ^ s))[G]) →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)]
      (ι →₀ (ZMod p)[G]) :=
  Finsupp.mapRange.linearMap
    ({ (MonoidAlgebra.primePowerReduction hs G).toAddMonoidHom with
      map_smul' := fun c x => by
        ext g
        change (MonoidAlgebra.primePowerReduction hs G (c • x)).coeff g =
          (ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) c •
            MonoidAlgebra.primePowerReduction hs G x).coeff g
        rw [MonoidAlgebra.primePowerReduction_apply, MonoidAlgebra.coeff_smul_apply,
          MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.primePowerReduction_apply]
        exact map_mul (ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)) c (x.coeff g) } :
      (ZMod (p ^ s))[G] →ₛₗ[ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)] (ZMod p)[G])

/-- Evaluation of the native free reduction is the original group-algebra map. -/
theorem primePowerFreeReduction_apply {p s : ℕ} (hs : 0 < s)
    (G : Type*) (ι : Type*) [Group G] (x : ι →₀ (ZMod (p ^ s))[G]) (i : ι) :
    primePowerFreeReduction hs G ι x i = MonoidAlgebra.primePowerReduction hs G (x i) :=
  rfl

/-- Each group coefficient is reduced by the literal prime-power coefficient map. -/
theorem primePowerFreeReduction_coeff {p s : ℕ} (hs : 0 < s)
    (G : Type*) (ι : Type*) [Group G] (x : ι →₀ (ZMod (p ^ s))[G]) (i : ι) (g : G) :
    (primePowerFreeReduction hs G ι x i).coeff g =
      ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) ((x i).coeff g) :=
  MonoidAlgebra.primePowerReduction_apply hs G (x i) g

/-- The native free reduction preserves the given free-coordinate inclusion. -/
theorem primePowerFreeReduction_single {p s : ℕ} (hs : 0 < s)
    (G : Type*) (ι : Type*) [Group G] (i : ι) (x : (ZMod (p ^ s))[G]) :
    primePowerFreeReduction hs G ι (Finsupp.single i x) =
      Finsupp.single i (MonoidAlgebra.primePowerReduction hs G x) :=
  Finsupp.mapRange_single (f := MonoidAlgebra.primePowerReduction hs G)
    (hf := map_zero _)

/-- Every residual free vector lifts through the original coefficient reduction. -/
theorem primePowerFreeReduction_surjective {p s : ℕ} (hs : 0 < s)
    (G : Type*) (ι : Type*) [Group G] :
    Function.Surjective (primePowerFreeReduction (p := p) hs G ι) :=
  Finsupp.mapRange_surjective (MonoidAlgebra.primePowerReduction hs G)
    (map_zero _) (MonoidAlgebra.primePowerReduction_surjective hs G)

/-- The kernel of native free coefficient reduction consists of actual
multiples of `p` in the same original free module. -/
theorem exists_nsmul_of_primePowerFreeReduction_eq_zero {p s : ℕ} (hs : 0 < s)
    (G : Type*) (ι : Type*) [Group G] [Finite G] [Finite ι] (hp : p ≠ 0)
    (x : ι →₀ (ZMod (p ^ s))[G]) (hx : primePowerFreeReduction hs G ι x = 0) :
    ∃ y : ι →₀ (ZMod (p ^ s))[G], p • y = x := by
  classical
  have hEach (i : ι) : ∃ y : (ZMod (p ^ s))[G], p • y = x i := by
    apply MonoidAlgebra.exists_nsmul_of_primePowerReduction_eq_zero hs G hp (x i)
    exact congrArg (fun z : ι →₀ (ZMod p)[G] => z i) hx
  choose y hy using hEach
  refine ⟨Finsupp.equivFunOnFinite.symm y, ?_⟩
  apply Finsupp.ext
  intro i
  change p • y i = x i
  exact hy i

/-- Literal coefficient reduction intertwines the two native free actions. -/
theorem primePowerFreeReduction_action {p s : ℕ} (hs : 0 < s)
    (G : Type*) (ι : Type*) [Group G] (g : G) (x : ι →₀ (ZMod (p ^ s))[G]) :
    primePowerFreeReduction hs G ι (free (ZMod (p ^ s)) G ι g x) =
      free (ZMod p) G ι g (primePowerFreeReduction hs G ι x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i x =>
    rw [finsupp_single, primePowerFreeReduction_single,
      primePowerFreeReduction_single, finsupp_single]
    apply congrArg (Finsupp.single i)
    ext δ
    rw [MonoidAlgebra.primePowerReduction_apply, coeff_ofMulAction,
      coeff_ofMulAction, MonoidAlgebra.primePowerReduction_apply]

/-- Generators of the given residual representation lift to an equivariant
regular basis over the original cyclic coefficient. The kernel and cardinality
conditions are imposed on the original reduction and module. No averaging over
the finite group is used. -/
theorem exists_primePowerFreeEquiv_lifting_generators (p s n : ℕ) [NeZero p]
    {G M V : Type*} [Group G] [Finite G] [AddCommGroup M] [AddCommGroup V]
    [Module (ZMod (p ^ s)) M] [Module (ZMod p) V]
    (ρ : Representation (ZMod (p ^ s)) G M) (σ : Representation (ZMod p) G V)
    (r : M →+ V) (hr : Function.Surjective r)
    (hKer : ∀ x : M, r x = 0 → ∃ y : M, p • y = x)
    (hAction : ∀ g x, r (ρ g x) = σ g (r x))
    (v : Fin n → V) (hv : Function.Surjective (freeLift σ v))
    (hCard : Nat.card M = (p ^ s) ^ (n * Nat.card G)) :
    ∃ e : (free (ZMod (p ^ s)) G (Fin n)).Equiv ρ,
      ∀ i : Fin n, r (e (Finsupp.single i (.single 1 1))) = v i := by
  classical
  let : NeZero (p ^ s) := ⟨pow_ne_zero s (NeZero.ne p)⟩
  let R := ZMod (p ^ s)
  let k := ZMod p
  let D := Fin n →₀ R[G]
  let u : Fin n → M := fun i => (hr (v i)).choose
  have hu (i : Fin n) : r (u i) = v i := (hr (v i)).choose_spec
  let f := freeLift ρ u
  have hReduction (x : Fin n →₀ k[G]) : ∃ z : D, r (f z) = freeLift σ v x := by
    induction x using Finsupp.induction_linear with
    | zero =>
      exact ⟨0, by rw [map_zero, map_zero, map_zero]⟩
    | add x y hx hy =>
      obtain ⟨zx, hx⟩ := hx
      obtain ⟨zy, hy⟩ := hy
      exact ⟨zx + zy, by rw [map_add, map_add, hx, hy, map_add]⟩
    | single i a =>
      induction a using MonoidAlgebra.induction_linear with
      | zero =>
        exact ⟨0, by rw [Finsupp.single_zero, map_zero, map_zero, map_zero]⟩
      | add a b ha hb =>
        obtain ⟨za, ha⟩ := ha
        obtain ⟨zb, hb⟩ := hb
        exact ⟨za + zb, by rw [map_add, map_add, ha, hb, Finsupp.single_add, map_add]⟩
      | single g a =>
        refine ⟨Finsupp.single i (.single g (a.val : R)), ?_⟩
        change r (freeLift ρ u (Finsupp.single i (.single g (a.val : R)))) =
          freeLift σ v (Finsupp.single i (.single g a))
        rw [freeLift_single_single, freeLift_single_single,
          Nat.cast_smul_eq_nsmul, map_nsmul, hAction, hu,
          ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hLift (y : M) : ∃ x : D, ∃ z : M, y = f x + p • z := by
    obtain ⟨v', hv'⟩ := hv (r y)
    obtain ⟨x, hx⟩ := hReduction v'
    have hZero : r (y - f x) = 0 := by
      rw [map_sub, hx, hv', sub_self]
    obtain ⟨z, hz⟩ := hKer (y - f x) hZero
    exact ⟨x, z, (sub_eq_iff_eq_add.mp hz.symm).trans (add_comm _ _)⟩
  let a : R[G] ≃ₗ[R] (G → R) := (MonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.linearEquivFunOnFinite R R G)
  let d : D ≃ₗ[R] (Fin n → R[G]) := Finsupp.linearEquivFunOnFinite R R[G] (Fin n)
  let : Finite R[G] := Finite.of_equiv (G → R) a.symm.toEquiv
  let : Finite D := Finite.of_equiv (Fin n → R[G]) d.symm.toEquiv
  have hGroup : Nat.card R[G] = (p ^ s) ^ Nat.card G := by
    rw [Nat.card_congr a.toEquiv, Nat.card_fun, Nat.card_zmod]
  have hSize : Nat.card D = Nat.card M := by
    rw [Nat.card_congr d.toEquiv, Nat.card_fun, Nat.card_fin, hGroup,
      ← pow_mul, Nat.mul_comm (Nat.card G) n, hCard]
  have hBij := ProCGroups.FiniteAlgebra.primePowerLinearMap_bijective_of_remainders_card
    p s f.toLinearMap hLift hSize
  refine ⟨f.ofBijective hBij, fun i => ?_⟩
  change r (freeLift ρ u (Finsupp.single i (.single 1 1))) = v i
  rw [freeLift_single_single, map_one, one_apply_eq_self, one_smul, hu]

/-- Every residual equivariant endomorphism lifts through the original
reduction on a supplied regular module. The construction lifts its generator
images and uses the same native `freeLift` as the regular basis theorem. -/
theorem exists_primePowerEndomorphism_lift (p s : ℕ) [NeZero p]
    {G M V ι : Type*} [Group G] [AddCommGroup M] [AddCommGroup V]
    [Module (ZMod (p ^ s)) M] [Module (ZMod p) V]
    (ρ : Representation (ZMod (p ^ s)) G M) (σ : Representation (ZMod p) G V)
    (e : (free (ZMod (p ^ s)) G ι).Equiv ρ)
    (r : M →+ V) (hr : Function.Surjective r)
    (hAction : ∀ g x, r (ρ g x) = σ g (r x))
    (D : σ.IntertwiningMap σ) :
    ∃ A : ρ.IntertwiningMap ρ, ∀ x, r (A x) = D (r x) := by
  classical
  let : NeZero (p ^ s) := ⟨pow_ne_zero s (NeZero.ne p)⟩
  let R := ZMod (p ^ s)
  let k := ZMod p
  let v : ι → M := fun i => e (Finsupp.single i (.single 1 1))
  let u : ι → M := fun i => (hr (D (r (v i)))).choose
  have hu (i : ι) : r (u i) = D (r (v i)) := (hr (D (r (v i)))).choose_spec
  let f := freeLift ρ u
  have hE : freeLift ρ v = e.toIntertwiningMap :=
    (freeLiftLEquiv ρ ι).symm_apply_apply e.toIntertwiningMap
  have hEVal (i : ι) (g : G) (a : R) :
      e (Finsupp.single i (.single g a)) = a • ρ g (v i) := by
    have h := congrArg (fun F : (free R G ι).IntertwiningMap ρ =>
      F (Finsupp.single i (.single g a))) hE
    exact h.symm.trans (freeLift_single_single ρ i g a v)
  have hr_smul (a : R) (x : M) : r (a • x) = (a.val : k) • r x := by
    calc
      r (a • x) = r ((a.val : R) • x) :=
        congrArg (fun c : R => r (c • x)) (ZMod.natCast_zmod_val a).symm
      _ = (a.val : k) • r x := map_natCast_smul r R k a.val x
  have hReduction (z : ι →₀ R[G]) : r (f z) = D (r (e z)) := by
    induction z using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i a =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp only [Finsupp.single_zero, map_zero]
      | add a b ha hb => simp only [Finsupp.single_add, map_add, ha, hb]
      | single g a =>
        change r (freeLift ρ u (Finsupp.single i (.single g a))) =
          D (r (e (Finsupp.single i (.single g a))))
        rw [freeLift_single_single, hEVal i g a]
        simp only [hr_smul, hAction, hu, map_smul, D.isIntertwining]
  refine ⟨f.comp e.symm.toIntertwiningMap, fun x => ?_⟩
  change r (f (e.symm x)) = D (r x)
  simpa only [e.apply_symm_apply] using hReduction (e.symm x)

end

end Representation
