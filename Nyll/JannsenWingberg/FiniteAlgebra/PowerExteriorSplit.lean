/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.ExteriorSquareProd

/-! # Power and exterior coordinates adapted to a split first layer -/

public section

namespace JannsenWingberg

open scoped TensorProduct

variable {R G S F : Type*} [CommRing R] [Group G]
  [AddCommGroup S] [Module R S] [AddCommGroup F] [Module R F]

local notation "E[" A "]" => ⋀[R]^2 A

/-- Separate the scalar power coordinates, the scalar exterior square, and the other
power and exterior coordinates. The chart sends a pure exterior product to its two
exterior components and its mixed tensor. -/
theorem exists_powerExteriorSplitEquiv
    (ρ : Representation R G S) (σ : Representation R G F) :
    let A := ρ.prod σ
    let J := σ.prod ((ρ.tprod σ).prod (exteriorSquareRepresentation σ))
    ∃ e : (A.prod (exteriorSquareRepresentation A)).Equiv
        (ρ.prod ((exteriorSquareRepresentation ρ).prod J)),
      (∀ (s : S) (f : F) (v : E[S × F]), (e ((s, f), v)).1 = s) ∧
      (∀ (s : S) (f : F) (v : E[S × F]), (e ((s, f), v)).2.1 =
        exteriorPower.map 2 (LinearMap.fst R S F) v) ∧
      ∀ (s : S) (f : F) (x y : S × F),
        e ((s, f), exteriorPower.ιMulti R 2 ![x, y]) =
          (s, exteriorPower.ιMulti R 2 ![x.1, y.1], f,
            x.1 ⊗ₜ[R] y.2 - y.1 ⊗ₜ[R] x.2, exteriorPower.ιMulti R 2 ![x.2, y.2]) := by
  intro A J
  obtain ⟨w, hw⟩ := exists_exteriorSquareProdEquiv ρ σ
  let L : ((S × F) × E[S × F]) ≃ₗ[R] (S × E[S] × F × (S ⊗[R] F) × E[F]) :=
    { toFun := fun x => (x.1.1, (w x.2).1, x.1.2, (w x.2).2)
      invFun := fun x => ((x.1, x.2.2.1), w.symm (x.2.1, x.2.2.2))
      left_inv := fun x => Prod.ext rfl (w.symm_apply_apply x.2)
      right_inv := fun x => congrArg
        (fun z : E[S] × (S ⊗[R] F) × E[F] => (x.1, z.1, x.2.2.1, z.2))
        (w.apply_symm_apply (x.2.1, x.2.2.2))
      map_add' := fun x y => congrArg
        (fun z : E[S] × (S ⊗[R] F) × E[F] => (x.1.1 + y.1.1, z.1, x.1.2 + y.1.2, z.2))
        (map_add w x.2 y.2)
      map_smul' := fun a x => congrArg
        (fun z : E[S] × (S ⊗[R] F) × E[F] => (a • x.1.1, z.1, a • x.1.2, z.2))
        (map_smul w a x.2) }
  let e : (A.prod (exteriorSquareRepresentation A)).Equiv
      (ρ.prod ((exteriorSquareRepresentation ρ).prod J)) :=
    { toLinearEquiv := L
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        rintro ⟨⟨s, f⟩, v⟩
        have hv := DFunLike.congr_fun (w.isIntertwining' g) v
        change w ((exteriorSquareRepresentation A) g v) =
          ((exteriorSquareRepresentation ρ).prod ((ρ.tprod σ).prod
            (exteriorSquareRepresentation σ))) g (w v) at hv
        change L ((A.prod (exteriorSquareRepresentation A)) g ((s, f), v)) =
          (ρ.prod ((exteriorSquareRepresentation ρ).prod J)) g (L ((s, f), v))
        exact congrArg
          (fun z : E[S] × (S ⊗[R] F) × E[F] => (ρ g s, z.1, σ g f, z.2)) hv }
  have hW : (LinearMap.fst R E[S] ((S ⊗[R] F) × E[F])).comp
      w.toLinearEquiv.toLinearMap = exteriorPower.map 2 (LinearMap.fst R S F) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    have hv : (![v 0, v 1] : Fin 2 → S × F) = v := by
      funext i
      fin_cases i <;> rfl
    rw [← hv]
    change (w (exteriorPower.ιMulti R 2 ![v 0, v 1])).1 =
      exteriorPower.map 2 (LinearMap.fst R S F) (exteriorPower.ιMulti R 2 ![v 0, v 1])
    rw [hw, exteriorPower.map_apply_ιMulti]
    congr 1
  refine ⟨e, fun _ _ _ => rfl, fun _ _ v => DFunLike.congr_fun hW v, ?_⟩
  intro s f x y
  change (s, (w (exteriorPower.ιMulti R 2 ![x, y])).1, f,
    (w (exteriorPower.ιMulti R 2 ![x, y])).2) = _
  rw [hw]

end JannsenWingberg
