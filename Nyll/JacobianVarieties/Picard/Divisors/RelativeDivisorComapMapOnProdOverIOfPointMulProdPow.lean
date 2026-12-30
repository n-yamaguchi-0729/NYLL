/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.ProdKerGraphComapMapOnProdOver

/-! # Pullback of products of powers of point divisors -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem _root_.AlgebraicGeometry.RelEffCartierDiv.comap_mapOnProdOver_I_ofPoint_and_mul_prod_pow
    {𝒞 S T T' : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] {g : T ⟶ S} {g' : T' ⟶ S}
    (φ : T ⟶ T') (hφ : φ ≫ g' = g) [IsAffineHom φ]
    (a : T' ⟶ 𝒞) (ha : a ≫ f = g')
    {ι : Type} [Fintype ι] (b : ι → (T' ⟶ 𝒞)) (hb : ∀ i, b i ≫ f = g') (e : ι → ℕ) :
    (RelEffCartierDiv.ofPoint f a ha).I.comap (mapOnProdOver f φ hφ) =
        (RelEffCartierDiv.ofPoint f (φ ≫ a) (by rw [Category.assoc, ha, hφ])).I ∧
      ((RelEffCartierDiv.ofPoint f a ha).I *
        ∏ i, (RelEffCartierDiv.ofPoint f (b i) (hb i)).I ^ (e i)).comap
          (mapOnProdOver f φ hφ) =
        (RelEffCartierDiv.ofPoint f (φ ≫ a) (by rw [Category.assoc, ha, hφ])).I *
          ∏ i, (RelEffCartierDiv.ofPoint f (φ ≫ b i)
            (by rw [Category.assoc, hb i, hφ])).I ^ (e i) := by
  have point (p : T' ⟶ 𝒞) (hp : p ≫ f = g') :
      (RelEffCartierDiv.ofPoint f p hp).I.comap (mapOnProdOver f φ hφ) =
        (RelEffCartierDiv.ofPoint f (φ ≫ p) (by rw [Category.assoc, hp, hφ])).I :=
    congrArg RelEffCartierDiv.I (RelEffCartierDiv.pullbackAlong_ofPoint f p hp φ hφ)
  refine ⟨point a ha, ?_⟩
  rw [Stacks.IdealSheaf.comap_mul, point a ha, Stacks.IdealSheaf.comap_finset_prod]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    (Stacks.IdealSheaf.comap_pow _ _ (e i)).trans (congrArg (· ^ e i) (point (b i) (hb i))))
