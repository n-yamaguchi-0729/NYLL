/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticConstantFieldCoverGroupTransport
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# First quotients of the actual finite constant covers

A marked isomorphism of the full arithmetic fundamental groups transports
the original finite constant covers. The computed arithmetic comparison
preserves their geometric kernels, even before correcting its base-point
conjugator. It therefore induces their actual first quotients. Geometric
inner changes of the original map remain geometric inner changes at every
finite constant stage.
-/

@[expose] public section

noncomputable section

open CategoryTheory ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k E κ : Type u) [Field k] [Field E] [Field κ]
  [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
  [IsSepClosure k κ] [IsSepClosure E κ] [IsSepClosed κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]

/-- The original geometric subgroup of a constant cover is unchanged by
viewing its structural map over the smaller ground field. -/
theorem arithmeticConstantFieldLift_geometric_iff
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (g : π₁ᵉᵗ(arithmeticConstantFieldLift k E κ f xi)) :
    arithmeticFundamentalGroupHom E κ
        (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
        (arithmeticConstantFieldLift k E κ f xi) g = 1 ↔
      arithmeticFundamentalGroupHom k κ
        (((pullback f).obj (originalConstantFieldCover k E)).hom ≫ f)
        (arithmeticConstantFieldLift k E κ f xi) g = 1 := by
  have hc := (arithmeticConstantFieldLift_qE_comparison k E κ f xi g).1
  constructor
  · intro h
    rw [h] at hc
    have hconj := hc.symm.trans
      (show (1 : Gal(κ/E)).restrictScalars k = 1 from rfl)
    have hmul := mul_inv_eq_one.mp hconj
    exact mul_left_cancel (hmul.trans (mul_one _).symm)
  · intro h
    rw [h, mul_one, mul_inv_cancel] at hc
    apply AlgEquiv.ext
    intro z
    exact congrArg (fun σ : Gal(κ/k) => σ z) hc

variable {Xs Xt : Scheme.{u}} [ConnectedSpace Xs] [ConnectedSpace Xt]
  (fs : Xs ⟶ Spec (.of k)) (ft : Xt ⟶ Spec (.of k))
  {Ωs Ωt : Type u} [Field Ωs] [Field Ωt] [IsSepClosed Ωs] [IsSepClosed Ωt]
  (xis : Spec (.of Ωs) ⟶ Xs) (xit : Spec (.of Ωt) ⟶ Xt)
  (α : π₁ᵉᵗ(xis) ≃ₜ* π₁ᵉᵗ(xit))
  (hα : ∀ g, arithmeticFundamentalGroupHom k κ ft xit (α g) =
    arithmeticFundamentalGroupHom k κ fs xis g)

local notation "xsE" => arithmeticConstantFieldLift k E κ fs xis
local notation "xtE" => arithmeticConstantFieldLift k E κ ft xit
local notation "qs" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst
    (CategoryTheory.Comma.hom (MorphismProperty.Comma.toComma
      (originalConstantFieldCover k E))) fs) xsE
local notation "qt" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst
    (CategoryTheory.Comma.hom (MorphismProperty.Comma.toComma
      (originalConstantFieldCover k E))) ft) xtE
local notation "T" => arithmeticConstantFieldCoverGroupTransport k E κ fs ft xis xit α hα

/-- The actual transported cover groups identify their original geometric
kernels over the same finite constant field. -/
theorem arithmeticConstantFieldCoverGroupTransport_geometricKernel :
    (qs).toMonoidHom.ker.map (T).toMonoidHom = (qt).toMonoidHom.ker := by
  have hg (g : π₁ᵉᵗ(xsE)) : qt (T g) = 1 ↔ qs g = 1 := by
    rw [arithmeticConstantFieldLift_geometric_iff k E κ ft xit,
      arithmeticConstantFieldCoverGroupTransport_arithmetic,
      ← arithmeticConstantFieldLift_geometric_iff k E κ fs xis]
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (hg b).mpr hb
  · intro h
    refine ⟨(T).symm g, ?_, (T).apply_symm_apply g⟩
    apply (hg ((T).symm g)).mp
    rwa [(T).apply_symm_apply]

/-- The induced first quotient of the literal constant-cover groups. -/
def arithmeticConstantFieldCoverFirstTransport :
    ArithmeticFirstQuotient (qs).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (qt).toMonoidHom.ker :=
  arithmeticFirstCongr (qs).toMonoidHom.ker (qt).toMonoidHom.ker T
    (arithmeticConstantFieldCoverGroupTransport_geometricKernel k E κ fs ft xis xit α hα)

/-- A first-quotient representative is transported by the original actual
covering-group equivalence. -/
theorem arithmeticConstantFieldCoverFirstTransport_mk (g : π₁ᵉᵗ(xsE)) :
    arithmeticConstantFieldCoverFirstTransport k E κ fs ft xis xit α hα
        (arithmeticFirstMk (qs).toMonoidHom.ker g) =
      arithmeticFirstMk (qt).toMonoidHom.ker (T g) := rfl

/-- A geometric inner change of the original full-group map induces a
geometric inner change of each actual constant cover's first-quotient map. -/
theorem exists_arithmeticConstantFieldCoverFirstTransport_inner
    (β : π₁ᵉᵗ(xis) ≃ₜ* π₁ᵉᵗ(xit))
    (hβ : ∀ g, arithmeticFundamentalGroupHom k κ ft xit (β g) =
      arithmeticFundamentalGroupHom k κ fs xis g)
    (δ : π₁ᵉᵗ(xit)) (hδ : arithmeticFundamentalGroupHom k κ ft xit δ = 1)
    (hinner : ∀ g, β g = δ * α g * δ⁻¹) :
    ∃ δ₁ : ArithmeticFirstQuotient (qt).toMonoidHom.ker,
      arithmeticFirstProjection qt δ₁ = 1 ∧
      ∀ g : ArithmeticFirstQuotient (qs).toMonoidHom.ker,
        arithmeticConstantFieldCoverFirstTransport k E κ fs ft xis xit β hβ g =
          δ₁ * arithmeticConstantFieldCoverFirstTransport k E κ fs ft xis xit α hα g *
            δ₁⁻¹ := by
  obtain ⟨δE, _, hE, hconj⟩ :=
    exists_arithmeticConstantFieldCoverGroupTransport_inner
      k E κ fs ft xis xit α hα β hβ δ hδ hinner
  refine ⟨arithmeticFirstMk (qt).toMonoidHom.ker δE, ?_, ?_⟩
  · exact (arithmeticFirstProjection_apply_mk qt δE).trans hE
  · intro g
    obtain ⟨b, rfl⟩ :=
      QuotientGroup.mk'_surjective (arithmeticFirstKernel (qs).toMonoidHom.ker) g
    let q := arithmeticFirstMk (qt).toMonoidHom.ker
    calc
      _ = q (arithmeticConstantFieldCoverGroupTransport k E κ fs ft xis xit β hβ b) :=
        arithmeticConstantFieldCoverFirstTransport_mk k E κ fs ft xis xit β hβ b
      _ = q (δE * T b * δE⁻¹) := congrArg q (hconj b)
      _ = q (δE * T b) * q δE⁻¹ := map_mul q (δE * T b) δE⁻¹
      _ = (q δE * q (T b)) * (q δE)⁻¹ :=
        congrArg₂ (· * ·) (map_mul q δE (T b)) (map_inv q δE)
      _ = _ := congrArg (fun z => q δE * z * (q δE)⁻¹)
        (arithmeticConstantFieldCoverFirstTransport_mk k E κ fs ft xis xit α hα b).symm

end AlgebraicGeometry.FiniteEtale
