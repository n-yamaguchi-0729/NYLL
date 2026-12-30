/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences

import Nyll.AlgebraicCurves.Models.Points.FieldEquivSymmMemEvalAtPointPlaceEqStalkClosedPointTo
import Nyll.AlgebraicCurves.Places.Evaluation.PlaceValueRestrictAlong
import Nyll.SchemeTheory.LocalGeometry.PointedStalkMap

/-! # Testing bilinear relations on a dense family of field-valued points -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Filter
open scoped Topology

namespace AlgebraicCurve.CurveModel

private def representedNear {X : Scheme.{0}} [IsIntegral X] (a : X.functionField) (z : X) : Prop :=
  ∃ (U : X.Opens) (h : genericPoint X ∈ U) (s : Γ(X, U)),
    z ∈ U ∧ X.presheaf.germ U _ h s = a

private theorem nearGeneric {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) (hf : f (genericPoint Y) = genericPoint X) (a : X.functionField) :
    ∀ᶠ z in 𝓝 (genericPoint Y), representedNear (X := X) a (f z) := by
  obtain ⟨U, h, s, e⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) a
  have mem : genericPoint Y ∈ f ⁻¹ᵁ U := f.mem_preimage.mpr (hf.symm ▸ h)
  exact Filter.eventually_of_mem ((f ⁻¹ᵁ U).isOpen.mem_nhds mem)
    fun _ hz => ⟨U, h, s, hz, e⟩

private theorem readPullback {k F L Ω : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    [Field L] [Algebra k L] [Field Ω] (M : CurveModel k F) {Y : Scheme.{0}} [IsIntegral Y]
    (q : Spec (.of Ω) ⟶ Y) (P : Place k L) (ι : k →+* Ω) (f : Y ⟶ M.C)
    (φ : F →ₐ[k] L) (hφ : φ.toRingHom.IsIntegral)
    (sq : q ≫ f = Spec.map (CommRingCat.ofHom ι) ≫
      (M.pointEquivPlace.symm (P.restrictAlong φ hφ)).val)
    (a : F) (b : Y.functionField)
    (ha : representedNear (X := M.C) (M.ffEquiv a) (f (q (IsLocalRing.closedPoint Ω))))
    (hb : ∀ (U : M.C.Opens) (h : genericPoint M.C ∈ U) (hy : genericPoint Y ∈ f ⁻¹ᵁ U)
      (s : Γ(M.C, U)), M.C.presheaf.germ U _ h s = M.ffEquiv a →
        Y.presheaf.germ (f ⁻¹ᵁ U) _ hy (f.app U s) = b) :
    ∃ (t : Y.presheaf.stalk (q (IsLocalRing.closedPoint Ω))) (c : k),
      algebraMap _ Y.functionField t = b ∧ (Scheme.stalkClosedPointTo q).hom t = ι c ∧
      P.HasValue (φ a) c := by
  obtain ⟨U, h, s, hz, hs⟩ := ha
  let p := M.pointEquivPlace.symm (P.restrictAlong φ hφ)
  let z := q (IsLocalRing.closedPoint Ω)
  have eq : f z = p.val (IsLocalRing.closedPoint k) :=
    Scheme.fieldPointSquare_closedPoint f q p.val ι sq
  have hp : p.val (IsLocalRing.closedPoint k) ∈ U := by rw [← eq]; exact hz
  let u := M.C.presheaf.germ U _ hp s
  have : Nonempty U := ⟨⟨_, h⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨z, hz⟩⟩
  refine ⟨Scheme.pointedStalkMap f q p.val ι sq u, Scheme.stalkClosedPointTo p.val u, ?_,
    ConcreteCategory.congr_hom (Scheme.pointedStalkMap_evaluation f q p.val ι sq) u, ?_⟩
  · have tr : (M.C.presheaf.stalkCongr (Inseparable.of_eq eq.symm)).hom u =
        M.C.presheaf.germ U _ hz s :=
      TopCat.Presheaf.germ_stalkSpecializes_apply _ hp (Inseparable.of_eq eq).specializes s
    unfold Scheme.pointedStalkMap
    rw [CommRingCat.comp_apply, tr, f.germ_stalkMap_apply U z hz,
      Y.algebraMap_germ_eq_germToFunctionField (show z ∈ f ⁻¹ᵁ U from hz)]
    exact hb U h ((genericPoint_specializes z).mem_open (f ⁻¹ᵁ U).isOpen hz) s hs
  · apply (Place.hasValue_restrictAlong_iff φ hφ P a _).mp
    have val := M.valueOfStalk p u
    have eu : algebraMap _ M.C.functionField u = M.ffEquiv a :=
      (M.C.algebraMap_germ_eq_germToFunctionField hp s).trans hs
    rw [eu, RingEquiv.symm_apply_apply, show M.pointEquivPlace p = P.restrictAlong φ hφ from
      M.pointEquivPlace.apply_symm_apply _] at val
    exact val

theorem sum_mul_eq_zero_of_sum_mul_eq_zero_of_dense_of_germ_eq
    {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra k F]
    (𝔐 : AlgebraicCurve.CurveModel k F)
    {F' : Type} [Field F'] [Algebra k F']
    (φ₀ φ₁ : F →ₐ[k] F') (hφ₀ : φ₀.toRingHom.IsIntegral) (hφ₁ : φ₁.toRingHom.IsIntegral)
    (X Y : Scheme.{0}) [IsIntegral X] [IsIntegral Y]
    (θ : X ⟶ 𝔐.C) (hθ : IsOpenMap θ.base)
    (d₀ d₁ : Y ⟶ X)
    (hdom₀ : d₀.base (genericPoint Y) = genericPoint X)
    (hdom₁ : d₁.base (genericPoint Y) = genericPoint X)
    (j : F →+* ↑X.functionField)
    (hpin : ∀ (z : F) (U : 𝔐.C.Opens) (hU : genericPoint 𝔐.C ∈ U) (hU' : genericPoint X ∈ θ ⁻¹ᵁ U)
      (sec : 𝔐.C.presheaf.obj (Opposite.op U)),
      (𝔐.C.presheaf.germ U (genericPoint 𝔐.C) hU).hom sec = 𝔐.ffEquiv z →
      (X.presheaf.germ (θ ⁻¹ᵁ U) (genericPoint X) hU').hom ((θ.app U).hom sec) = j z)
    (δ₀ δ₁ : ↑X.functionField →+* ↑Y.functionField)
    (hδ₀ : ∀ (U : X.Opens) (hU : genericPoint X ∈ U) (hU' : genericPoint Y ∈ d₀ ⁻¹ᵁ U) (sec :
      X.presheaf.obj (Opposite.op U)),
      δ₀ ((X.presheaf.germ U (genericPoint X) hU).hom sec) = (Y.presheaf.germ (d₀ ⁻¹ᵁ U)
        (genericPoint Y) hU').hom ((d₀.app U).hom sec))
    (hδ₁ : ∀ (U : X.Opens) (hU : genericPoint X ∈ U) (hU' : genericPoint Y ∈ d₁ ⁻¹ᵁ U) (sec :
      X.presheaf.obj (Opposite.op U)),
      δ₁ ((X.presheaf.germ U (genericPoint X) hU).hom sec) = (Y.presheaf.germ (d₁ ⁻¹ᵁ U)
        (genericPoint Y) hU').hom ((d₁.app U).hom sec))
    (Ω : Type) [Field Ω] (ι : k →+* Ω)
    (hD : Dense {y : ↥Y | ∃ (y' : Spec (CommRingCat.of Ω) ⟶ Y) (P : Place k F'),
      y'.base (IsLocalRing.closedPoint Ω) = y ∧
      y' ≫ d₀ ≫ θ = Spec.map (CommRingCat.ofHom ι) ≫ (𝔐.pointEquivPlace.symm (P.restrictAlong φ₀
        hφ₀)).val ∧
      y' ≫ d₁ ≫ θ = Spec.map (CommRingCat.ofHom ι) ≫ (𝔐.pointEquivPlace.symm (P.restrictAlong φ₁
        hφ₁)).val}) :
    ∀ (n : ℕ) (x y : Fin n → F),
      (∑ i, φ₀ (x i) * φ₁ (y i)) = 0 → (∑ i, δ₀ (j (x i)) * δ₁ (j (y i))) = 0 := by
  intro n x y hrel
  by_contra hn
  have : IsDominant θ := ⟨hθ.isOpen_range.dense ⟨_, Set.mem_range_self (genericPoint X)⟩⟩
  have ht := AlgebraicGeometry.map_genericPoint_of_isDominant θ
  let r : Y.functionField := ∑ i, δ₀ (j (x i)) * δ₁ (j (y i))
  have left := eventually_all.mpr fun i : Fin n => nearGeneric (d₀ ≫ θ)
    ((congrArg θ.base hdom₀).trans ht) (𝔐.ffEquiv (x i))
  have right := eventually_all.mpr fun i : Fin n => nearGeneric (d₁ ≫ θ)
    ((congrArg θ.base hdom₁).trans ht) (𝔐.ffEquiv (y i))
  have inv := nearGeneric (𝟙 Y) rfl r⁻¹
  obtain ⟨W, sub, hW, mem⟩ := mem_nhds_iff.mp (inv.and (left.and right))
  obtain ⟨z, ⟨q, P, rfl, sq₀, sq₁⟩, hz⟩ := hD.exists_mem_open hW ⟨_, mem⟩
  obtain ⟨⟨U, hu, s, m, e⟩, hx, hy⟩ := sub hz
  have : Nonempty U := ⟨⟨_, hu⟩⟩
  let w := q (IsLocalRing.closedPoint Ω)
  let t := Y.presheaf.germ U w m s
  have et : algebraMap _ Y.functionField t = r⁻¹ :=
    (Y.algebraMap_germ_eq_germToFunctionField m s).trans e
  have pin (V : 𝔐.C.Opens) (h : genericPoint 𝔐.C ∈ V) : genericPoint X ∈ θ ⁻¹ᵁ V :=
    θ.mem_preimage.mpr (ht.symm ▸ h)
  choose a c ea ec va using fun i =>
    readPullback 𝔐 q P ι (d₀ ≫ θ) φ₀ hφ₀ sq₀ (x i) (δ₀ (j (x i))) (hx i)
      fun V h hy' u e' => (hδ₀ _ (pin V h) hy' (θ.app V u)).symm.trans
        (congrArg δ₀ (hpin _ V h (pin V h) u e'))
  choose b d eb ed vb using fun i =>
    readPullback 𝔐 q P ι (d₁ ≫ θ) φ₁ hφ₁ sq₁ (y i) (δ₁ (j (y i))) (hy i)
      fun V h hy' u e' => (hδ₁ _ (pin V h) hy' (θ.app V u)).symm.trans
        (congrArg δ₁ (hpin _ V h (pin V h) u e'))
  have sum : P.HasValue (∑ i, φ₀ (x i) * φ₁ (y i)) (∑ i, c i * d i) :=
    Place.HasValue.sum Finset.univ fun i _ => (va i).mul (vb i)
  rw [hrel] at sum
  have zero : (Scheme.stalkClosedPointTo q).hom (∑ i, a i * b i) = 0 := by
    rw [map_sum, ← map_zero ι, ← sum.unique P.hasValue_zero, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ec, ed, map_mul]
  have one : (∑ i, a i * b i) * t = 1 := by
    apply IsFractionRing.injective (Y.presheaf.stalk w) Y.functionField
    simp only [map_mul, map_sum, et, map_one]
    refine Eq.trans (congrArg (· * r⁻¹) ?_) (mul_inv_cancel₀ hn)
    exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (ea i) (eb i)
  have impossible := congrArg (Scheme.stalkClosedPointTo q).hom one
  rw [map_mul, zero, zero_mul, map_one] at impossible
  exact zero_ne_one impossible

end AlgebraicCurve.CurveModel
