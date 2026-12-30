/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveExteriorSquare

/-! # The exterior square of a product representation -/

public section

noncomputable section

namespace JannsenWingberg

open scoped TensorProduct

variable {R G M N : Type*} [CommRing R] [Group G]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

local notation "E[" A "]" => ⋀[R]^2 A
local notation "wedge[" x ", " y "]" => exteriorPower.ιMulti R 2 ![x, y]

private theorem finTwo_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  (Fin.forall_fin_two (p := fun j => j = 0 ∨ j = 1)).mpr ⟨Or.inl rfl, Or.inr rfl⟩ i

private theorem exteriorSquare_map_wedge {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (f : A →ₗ[R] B) (x y : A) :
    exteriorPower.map 2 f (wedge[x, y]) = wedge[f x, f y] := by
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem exteriorSquare_swap {A : Type*} [AddCommGroup A] [Module R A] (x y : A) :
    wedge[y, x] = -wedge[x, y] := by
  have h : (![x, y] : Fin 2 → A) ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
    funext i
    rcases finTwo_cases i with rfl | rfl
    · rw [Function.comp_apply, Equiv.swap_apply_left]
      rfl
    · rw [Function.comp_apply, Equiv.swap_apply_right]
      rfl
  change (exteriorPower.ιMulti R 2) ![y, x] = _
  rw [← h]
  exact (exteriorPower.ιMulti R 2).map_swap ![x, y] (by decide : (0 : Fin 2) ≠ 1)

private theorem wedge_zero_right {A : Type*} [AddCommGroup A] [Module R A] (x : A) :
    wedge[x, (0 : A)] = 0 := by
  rw [← tensorToExteriorSquare_tmul, TensorProduct.tmul_zero, map_zero]

private theorem wedge_zero_left {A : Type*} [AddCommGroup A] [Module R A] (x : A) :
    wedge[(0 : A), x] = 0 := by
  rw [← tensorToExteriorSquare_tmul, TensorProduct.zero_tmul, map_zero]

private theorem exteriorSquare_ext_pairs {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    {f g : E[A] →ₗ[R] B} (h : ∀ x y, f (wedge[x, y]) = g (wedge[x, y])) : f = g := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  have hv : (![v 0, v 1] : Fin 2 → A) = v := by
    funext i
    fin_cases i <;> rfl
  simpa only [LinearMap.compAlternatingMap_apply, hv] using h (v 0) (v 1)

private def mixedTensorAlternating : (M × N) [⋀^Fin 2]→ₗ[R] (M ⊗[R] N) where
  toFun v := (v 0).1 ⊗ₜ[R] (v 1).2 - (v 1).1 ⊗ₜ[R] (v 0).2
  map_update_add' v i x y := by
    rcases finTwo_cases i with rfl | rfl
    · simp only [Function.update_self,
        Function.update_of_ne (Ne.symm Fin.zero_ne_one : (1 : Fin 2) ≠ 0),
        Prod.fst_add, Prod.snd_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    · simp only [Function.update_self, Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1),
        Prod.fst_add, Prod.snd_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
  map_update_smul' v i a x := by
    rw [RingHom.id_apply]
    rcases finTwo_cases i with rfl | rfl
    · simp only [Function.update_self,
        Function.update_of_ne (Ne.symm Fin.zero_ne_one : (1 : Fin 2) ≠ 0),
        Prod.smul_fst, Prod.smul_snd, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]
    · simp only [Function.update_self, Function.update_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1),
        Prod.smul_fst, Prod.smul_snd, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_sub]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change v 0 = v 1 at hv
      change (v 0).1 ⊗ₜ[R] (v 1).2 - (v 1).1 ⊗ₜ[R] (v 0).2 = 0
      rw [hv, sub_self]
    · change v 1 = v 0 at hv
      change (v 0).1 ⊗ₜ[R] (v 1).2 - (v 1).1 ⊗ₜ[R] (v 0).2 = 0
      rw [hv, sub_self]
    · exact False.elim (hij rfl)

private def exteriorSquareProdForward :
    E[M × N] →ₗ[R] E[M] × (M ⊗[R] N) × E[N] :=
  (exteriorPower.map 2 (LinearMap.fst R M N)).prod
    ((exteriorPower.alternatingMapLinearEquiv mixedTensorAlternating).prod
      (exteriorPower.map 2 (LinearMap.snd R M N)))

private theorem exteriorSquareProdForward_wedge (x y : M × N) :
    exteriorSquareProdForward (wedge[x, y]) =
      (wedge[x.1, y.1], x.1 ⊗ₜ[R] y.2 - y.1 ⊗ₜ[R] x.2, wedge[x.2, y.2]) := by
  change (exteriorPower.map 2 (LinearMap.fst R M N) (wedge[x, y]),
    exteriorPower.alternatingMapLinearEquiv mixedTensorAlternating (wedge[x, y]),
    exteriorPower.map 2 (LinearMap.snd R M N) (wedge[x, y])) = _
  rw [exteriorSquare_map_wedge, exteriorSquare_map_wedge,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private def exteriorSquareProdCross :
    (M ⊗[R] N) →ₗ[R] E[M × N] :=
  tensorToExteriorSquare.comp (TensorProduct.map (LinearMap.inl R M N) (LinearMap.inr R M N))

private theorem exteriorSquareProdCross_tmul (x : M) (y : N) :
    exteriorSquareProdCross (x ⊗ₜ[R] y) = wedge[(x, 0), (0, y)] := by
  rw [exteriorSquareProdCross, LinearMap.comp_apply, TensorProduct.map_tmul,
    tensorToExteriorSquare_tmul, LinearMap.inl_apply, LinearMap.inr_apply]

private def exteriorSquareProdInverse :
    (E[M] × (M ⊗[R] N) × E[N]) →ₗ[R] E[M × N] :=
  (exteriorPower.map 2 (LinearMap.inl R M N)).coprod
    (exteriorSquareProdCross.coprod (exteriorPower.map 2 (LinearMap.inr R M N)))

private theorem exteriorSquareProdInverse_comp_forward :
    (exteriorSquareProdInverse (R := R) (M := M) (N := N)).comp
      exteriorSquareProdForward = LinearMap.id := by
  apply exteriorSquare_ext_pairs
  intro x y
  rw [LinearMap.comp_apply, LinearMap.id_apply, exteriorSquareProdForward_wedge]
  simp only [exteriorSquareProdInverse, LinearMap.coprod_apply, exteriorSquare_map_wedge,
    LinearMap.inl_apply, LinearMap.inr_apply, map_sub, exteriorSquareProdCross_tmul]
  have hx : x = (x.1, 0) + (0, x.2) := Prod.ext (add_zero x.1).symm (zero_add x.2).symm
  have hy : y = (y.1, 0) + (0, y.2) := Prod.ext (add_zero y.1).symm (zero_add y.2).symm
  calc
    _ = wedge[(x.1, 0) + (0, x.2), (y.1, 0) + (0, y.2)] := by
      conv_rhs =>
        simp only [← tensorToExteriorSquare_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
          map_add]
      simp only [tensorToExteriorSquare_tmul]
      rw [exteriorSquare_swap (x := (0, x.2)) (y := (y.1, 0))]
      abel
    _ = wedge[x, y] := congrArg₂ (fun a b : M × N => wedge[a, b]) hx.symm hy.symm

private theorem exteriorSquareProdForward_comp_inverse :
    (exteriorSquareProdForward (R := R) (M := M) (N := N)).comp
      exteriorSquareProdInverse = LinearMap.id := by
  let F := exteriorSquareProdForward (R := R) (M := M) (N := N)
  have hLeft : F.comp (exteriorPower.map 2 (LinearMap.inl R M N)) =
      LinearMap.inl R E[M] ((M ⊗[R] N) × E[N]) := by
    apply exteriorSquare_ext_pairs
    intro x y
    simp only [LinearMap.comp_apply, exteriorSquare_map_wedge, LinearMap.inl_apply,
      F, exteriorSquareProdForward_wedge, TensorProduct.tmul_zero, sub_zero, wedge_zero_right]
    rfl
  have hCross : F.comp exteriorSquareProdCross =
      (LinearMap.inr R E[M] ((M ⊗[R] N) × E[N])).comp
        (LinearMap.inl R (M ⊗[R] N) E[N]) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, exteriorSquareProdCross_tmul, F,
      exteriorSquareProdForward_wedge,
      LinearMap.inr_apply, LinearMap.inl_apply, TensorProduct.tmul_zero,
      sub_zero, wedge_zero_left, wedge_zero_right]
  have hRight : F.comp (exteriorPower.map 2 (LinearMap.inr R M N)) =
      (LinearMap.inr R E[M] ((M ⊗[R] N) × E[N])).comp
        (LinearMap.inr R (M ⊗[R] N) E[N]) := by
    apply exteriorSquare_ext_pairs
    intro x y
    simp only [LinearMap.comp_apply, exteriorSquare_map_wedge, LinearMap.inr_apply,
      F, exteriorSquareProdForward_wedge, TensorProduct.zero_tmul, sub_zero, wedge_zero_left]
  change F.comp _ = _
  rw [exteriorSquareProdInverse, LinearMap.comp_coprod, LinearMap.comp_coprod,
    hLeft, hCross, hRight,
    ← LinearMap.comp_coprod, LinearMap.coprod_inl_inr, LinearMap.comp_id, LinearMap.coprod_inl_inr]

/-- The exterior square of a product representation splits into the two exterior squares
and the mixed diagonal tensor representation. The formula uses the specified order of
the two factors. -/
theorem exists_exteriorSquareProdEquiv
    (ρ : Representation R G M) (σ : Representation R G N) :
    ∃ e : (exteriorSquareRepresentation (ρ.prod σ)).Equiv
      ((exteriorSquareRepresentation ρ).prod ((ρ.tprod σ).prod (exteriorSquareRepresentation σ))),
      ∀ x y : M × N, e (wedge[x, y]) =
        (wedge[x.1, y.1], x.1 ⊗ₜ[R] y.2 - y.1 ⊗ₜ[R] x.2, wedge[x.2, y.2]) := by
  let f : (exteriorSquareRepresentation (ρ.prod σ)).IntertwiningMap
      ((exteriorSquareRepresentation ρ).prod ((ρ.tprod σ).prod (exteriorSquareRepresentation σ))) :=
    { toLinearMap := exteriorSquareProdForward
      isIntertwining' := by
        intro g
        apply exteriorSquare_ext_pairs
        intro x y
        simp only [LinearMap.comp_apply, Representation.prod, exteriorSquareRepresentation,
          MonoidHom.coe_mk, OneHom.coe_mk, Representation.tprod_apply, LinearMap.prodMap_apply,
          exteriorSquare_map_wedge, exteriorSquareProdForward_wedge, map_sub,
          TensorProduct.map_tmul] }
  have hL : Function.LeftInverse exteriorSquareProdInverse f :=
    fun x => DFunLike.congr_fun exteriorSquareProdInverse_comp_forward x
  have hR : Function.RightInverse exteriorSquareProdInverse f :=
    fun x => DFunLike.congr_fun exteriorSquareProdForward_comp_inverse x
  exact ⟨f.ofBijective ⟨hL.injective, hR.surjective⟩, exteriorSquareProdForward_wedge⟩

end JannsenWingberg
