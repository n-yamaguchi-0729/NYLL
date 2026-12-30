/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.CurveExtension
public import Nyll.EtaleCohomology.Frobenius.IntegralExtension
public import Nyll.EtaleCohomology.Frobenius.Realizable
import Nyll.EtaleCohomology.Frobenius.CurveBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTopCohomologyCoinvariants

/-!
# A constant block in a pure family on an open of the affine line

Use the top compact support calculation for all three representations.
Only the quotient needs the curve weight bound. The middle lattice may
change, so its top cohomology is first transported along an isogeny.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology Representation
open scoped Matrix

namespace EtaleCohomology

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime] [IsNoetherian X.obj]
    [ConnectedSpace X.obj] {k : Type u} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [IsAffine X.obj] (e : X.obj ⟶ Spec (.of (Polynomial k))) [IsOpenImmersion e]
    (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) = f)
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar]
    [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
    (p n : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ n)
    (hℓ : ℓ ≠ p) (x : GeometricPoint X.obj) (ι : ℚ_[ℓ] →+* ℂ)

include he j kbar hcard hℓ in
/-- An arithmetic constant block whose quotient has pointwise weight
zero injects into the geometric coinvariants. -/
theorem disjoint_of_pure_curve_blocks
    {r a c : ℕ} {J : Matrix (Fin r) (Fin a) ℤ_[ℓ]} {J' : Matrix (Fin a) (Fin r) ℤ_[ℓ]}
    {K : Matrix (Fin c) (Fin r) ℤ_[ℓ]} {K' : Matrix (Fin r) (Fin c) ℤ_[ℓ]}
    (hs : IsSplitting J J' K K')
    {T : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[ℓ]} (hT : Continuous T)
    {γ : EtaleFundamentalGroup X.obj x →* GL (Fin c) ℚ_[ℓ]} (hγ : Continuous γ)
    (hJ : ∀ g, (T g).val * J.map (PadicInt.Coe.ringHom (p := ℓ)) =
      J.map (PadicInt.Coe.ringHom (p := ℓ)))
    (hK : ∀ g, K.map (PadicInt.Coe.ringHom (p := ℓ)) * (T g).val =
      (γ g).val * K.map (PadicInt.Coe.ringHom (p := ℓ)))
    (hp : ∀ (y : closedPoints X.obj) (z : ℂ),
      ((γ (geometricFrobeniusFamily f x y)).val.charpoly.map ι).IsRoot z → ‖z‖ = 1) :
    Disjoint (LinearMap.range (Matrix.toLin' (J.map (PadicInt.Coe.ringHom (p := ℓ)))))
      (Coinvariants.ker ((matrixRepresentation T).comp
        (etaleFundamentalGroupMap f x).toMonoidHom.ker.subtype)) := by
  let α : EtaleFundamentalGroup X.obj x →* GL (Fin a) ℚ_[ℓ] := 1
  have hα : Continuous α := continuous_const
  let H := (etaleFundamentalGroupMap f x).toMonoidHom.ker
  let b := PadicInt.Coe.ringHom (p := ℓ)
  have hj (g) : (T g).val * J.map b = J.map b * (α g).val :=
    (hJ g).trans (Matrix.mul_one _).symm
  let i := blockActionMap H α T (J.map b) hj
  let q := blockActionMap H T γ (K.map b) (fun g => (hK g).symm)
  have hex : Function.Exact i q := (hs.map b).exact
  have hq : Function.Surjective q := (hs.map b).mulVec_surjective
  obtain ⟨M, u, v, hw, hu, l, m, N, hl, hm⟩ :=
    exists_shortExact_of_blocks B X x hT hs hα hγ hj hK
  let t := LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso
    B X ℓ f j kbar l m N hl hm 2
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  obtain ⟨φ, hφ⟩ := surjective_etaleFundamentalGroupMap_isAlgClosed k kbar f x
    (finiteFieldFrobenius p n hcard (x.map f))⁻¹
  obtain ⟨eA, hA⟩ := curveCoinvariantsInput B X ℓ k f j kbar p n hcard hℓ x α hα φ hφ
  obtain ⟨eV, -⟩ := curveCoinvariantsInput B X ℓ k f j kbar p n hcard hℓ x T hT φ hφ
  obtain ⟨eC, -⟩ := curveCoinvariantsInput B X ℓ k f j kbar p n hcard hℓ x γ hγ φ hφ
  refine disjoint_of_curve_extension B X ℓ f j kbar p n hcard hℓ ι i q hex hq u v hw hu
    (eA.trans (constantCoinvariantsEquiv H a)) (t.toLinearEquiv.symm.trans eV) eC ?_ ?_
  · intro y
    apply eA.injective
    rw [hA, map_smul]
    exact congrArg (fun z => ((p ^ n : ℕ) : ℚ_[ℓ]) • z)
      (constantCoinvariants_frobenius H φ (eA y))
  · intro _
    obtain ⟨hmix, hr⟩ := mixed_and_realizable_of_norm_eq_one f x ι γ (p ^ n) hγ hp
    exact weilIICurveBoundOpenAffineLine B X ℓ k f e he j kbar p n hcard hℓ x γ hγ ι 0 hmix hr 1

end EtaleCohomology
