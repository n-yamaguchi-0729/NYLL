/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction

/-! # Cup equivariance detected by a normalized pair -/

public section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP

universe u

attribute [local instance] continuousH1ZModModule

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : ℕ)

local notation "H" => ContinuousH1ZMod (p := p) (G := G)
local notation "C" => continuousCohomologyZModPLifted p G 2

/-- Naturality and the rank-one trace make a scalarized cup transform by the
eigenvalue of a marked class pairing to one with a fixed class. -/
theorem scalarizedH1Cup_restriction_eq_of_marked (f : G →ₜ* G)
    (tr : C ≃+ ZMod p) (b : H →ₗ[ZMod p] H →ₗ[ZMod p] ZMod p)
    (hb : ∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := G) x y))
    (ν w : H) (a : ZMod p)
    (hν : continuousH1ZModRestriction (p := p) f ν = ν)
    (hw : continuousH1ZModRestriction (p := p) f w = a • w)
    (hων : b w ν = 1) (x y : H) :
    b (continuousH1ZModRestriction (p := p) f x) (continuousH1ZModRestriction (p := p) f y) =
      a * b x y := by
  let d : C →+ C := (continuousCohomologyZModPMapLifted p f 2).hom.toLinearMap.toAddMonoidHom
  let u : ZMod p →ₗ[ZMod p] ZMod p :=
    (tr.toAddMonoidHom.comp (d.comp tr.symm.toAddMonoidHom)).toZModLinearMap p
  have hCup (x y : H) :
      u (b x y) =
        b (continuousH1ZModRestriction (p := p) f x)
          (continuousH1ZModRestriction (p := p) f y) := by
    change tr (d (tr.symm (b x y))) = _
    rw [hb, tr.symm_apply_apply, hb]
    have hMap := continuousCohomologyZModPMapLifted_continuousH1Cup (p := p) f x y
    exact congrArg tr hMap
  have hOne : u 1 = a := by
    calc
      u 1 = u (b w ν) := congrArg u hων.symm
      _ = b (a • w) ν := (hCup w ν).trans (congrArg₂ (fun m n => b m n) hw hν)
      _ = a := by rw [map_smul, LinearMap.smul_apply, hων, smul_eq_mul, mul_one]
  calc
    b (continuousH1ZModRestriction (p := p) f x) (continuousH1ZModRestriction (p := p) f y) =
        u (b x y) := (hCup x y).symm
    _ = u (b x y • (1 : ZMod p)) := by
      rw [smul_eq_mul, mul_one]
    _ = a * b x y := by rw [map_smul, hOne, smul_eq_mul, mul_comm]

/-- Two traces and their scalarized cups coincide when they send the cup of the
same marked classes to one. The argument works over every `ZMod` coefficient,
so it retains a selected integral pairing without a new normalization. -/
theorem scalarizedH1Cup_unique_of_marked
    (tr₁ tr₂ : C ≃+ ZMod p)
    (b₁ b₂ : H →ₗ[ZMod p] H →ₗ[ZMod p] ZMod p)
    (hb₁ : ∀ x y, b₁ x y = tr₁ (continuousH1CupProductLifted (p := p) (G := G) x y))
    (hb₂ : ∀ x y, b₂ x y = tr₂ (continuousH1CupProductLifted (p := p) (G := G) x y))
    (ν w : H) (hων₁ : b₁ w ν = 1) (hων₂ : b₂ w ν = 1) :
    tr₁ = tr₂ ∧ b₁ = b₂ := by
  let u : ZMod p →ₗ[ZMod p] ZMod p :=
    (tr₂.toAddMonoidHom.comp tr₁.symm.toAddMonoidHom).toZModLinearMap p
  have hCup (x y : H) : u (b₁ x y) = b₂ x y := by
    change tr₂ (tr₁.symm (b₁ x y)) = b₂ x y
    rw [hb₁ x y, tr₁.symm_apply_apply, hb₂ x y]
  have hOne : u 1 = 1 :=
    (congrArg u hων₁.symm).trans ((hCup w ν).trans hων₂)
  have hId : u = LinearMap.id := LinearMap.ext_ring hOne
  have hTr : tr₁ = tr₂ := by
    apply AddEquiv.ext
    intro c
    have h := LinearMap.congr_fun hId (tr₁ c)
    change tr₂ (tr₁.symm (tr₁ c)) = tr₁ c at h
    rw [tr₁.symm_apply_apply] at h
    exact h.symm
  refine ⟨hTr, ?_⟩
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact (hb₁ x y).trans
    ((congrArg (fun tr : C ≃+ ZMod p =>
      tr (continuousH1CupProductLifted (p := p) (G := G) x y)) hTr).trans (hb₂ x y).symm)

end JannsenWingberg
