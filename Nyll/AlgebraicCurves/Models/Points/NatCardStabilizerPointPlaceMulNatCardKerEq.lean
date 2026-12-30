/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Models.ConstantExtension.SemilinearAutBaseAutEqPointPlaceEqSmul

import Nyll.AlgebraicCurves.Models.ConstantExtension.SemilinearActionUniqueness

/-! # Stabilizer cardinalities under a quotient action -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicCurves.Models.Proofs
open CurveModel_exists_semilinearAut_baseAut_eq_and_pointEquivPlace_eq_smul
open AlgebraicCurve.CurveModel.GalPtSol

universe u v

namespace AlgebraicCurve.CurveModel

private theorem countPreimage {G H : Type*} [Group G] [Group H]
    (f : G →* H) (onto : Function.Surjective f) (P : H → Prop) (Q : G → Prop)
    (test : ∀ g, P (f g) ↔ Q g) :
    Nat.card {h // P h} * Nat.card f.ker = Nat.card {g // Q g} := by
  choose r hr using onto
  have image (h : H) (n : f.ker) : f (r h * n.val) = h := by
    rw [map_mul, hr, MonoidHom.mem_ker.mp n.property, mul_one]
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun t => ⟨r t.1.val * t.2.val,
        (test _).mp (by rw [image]; exact t.1.property)⟩
      invFun := fun g => (⟨f g.val, (test _).mpr g.property⟩,
        ⟨(r (f g.val))⁻¹ * g.val, MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hr,
          inv_mul_cancel])⟩)
      left_inv := ?_
      right_inv := fun g => Subtype.ext (mul_inv_cancel_left _ _) }
  rintro ⟨h, n⟩
  exact Prod.ext (Subtype.ext (image _ _))
    (Subtype.ext (show (r (f (r h.val * n.val)))⁻¹ * (r h.val * n.val) = n.val by
      rw [image, inv_mul_cancel_left]))

theorem natCard_stabilizer_pointEquivPlace_mul_natCard_ker_eq
    {k : Type u} [Field k] [IsAlgClosed k] {L : Type v} [Field L] [Algebra k L]
    (M : CurveModel k L)
    (F : Type v) [Field F] [Algebra k F] [Algebra F L] [IsScalarTower k F L] [FiniteDimensional F L]
    (G₀ : Type u) [Group G₀] [Finite G₀] (ρ : G₀ →* Aut M.C)
    (hρ : ∀ g : G₀, (ρ g).asIso.hom ≫ M.toBase = M.toBase)
    (θ : G₀ →* (L ≃ₐ[F] L)) (hθsurj : Function.Surjective θ)
    (hθ : ∀ (g : G₀) (U : M.C.Opens) [Nonempty (Scheme.Opens.toScheme U)]
        [Nonempty (Scheme.Opens.toScheme ((ρ g).asIso.inv ⁻¹ᵁ U))] (f : Γ(M.C, U)),
        θ g (M.ffEquiv.symm (M.C.germToFunctionField U f)) =
          M.ffEquiv.symm (M.C.germToFunctionField ((ρ g).asIso.inv ⁻¹ᵁ U)
            ((ρ g).asIso.inv.app U f)))
    (_hθker : ∀ g : G₀, θ g = 1 ↔ ρ g = 1)
    (x : {p : Spec (CommRingCat.of k) ⟶ M.C // p ≫ M.toBase = 𝟙 _}) :
    Nat.card {σ : L ≃ₐ[F] L // SemilinearAut.ofAlgAut (σ.restrictScalars k) • M.pointEquivPlace x =
      M.pointEquivPlace x} *
        Nat.card θ.ker =
      Nat.card {g : G₀ // x.val ≫ (ρ g).asIso.hom = x.val} := by
  apply countPreimage θ hθsurj
  intro g
  let e := (ρ g).asIso
  let σ := SemilinearAut.ofAlgAut ((θ g).restrictScalars k)
  have id : Spec.map (CommRingCat.ofHom ((1 : k ≃+* k) : k →+* k)) = 𝟙 _ :=
    Spec.map_id (.of k)
  have base : e.inv ≫ M.toBase =
      M.toBase ≫ Spec.map (CommRingCat.ofHom ((1 : k ≃+* k) : k →+* k)) := by
    rw [id, Category.comp_id, Iso.inv_comp_eq]
    exact (hρ g).symm
  have eq : σ = gSL M e.symm 1 base := by
    apply M.semilinearAut_eq_of_germ_action e.symm
    · intro U hu hv t
      exact @hθ g U hu hv t
    · exact germ_clause M e.symm 1 base
  let y : {p : Spec (.of k) ⟶ M.C // p ≫ M.toBase = 𝟙 _} :=
    ⟨x.val ≫ e.hom, by rw [Category.assoc]; exact (congrArg (x.val ≫ ·) (hρ g)).trans x.property⟩
  have action : M.pointEquivPlace y = σ • M.pointEquivPlace x := by
    rw [eq]
    apply point_clause M e.symm 1 base
    rw [id, Category.id_comp]
    exact (Category.assoc _ _ _).trans
      ((congrArg (x.val ≫ ·) e.hom_inv_id).trans (Category.comp_id _))
  change σ • M.pointEquivPlace x = M.pointEquivPlace x ↔ y.val = x.val
  rw [← action, M.pointEquivPlace.injective.eq_iff, Subtype.ext_iff]

end AlgebraicCurve.CurveModel
