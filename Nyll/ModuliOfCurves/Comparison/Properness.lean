/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.StrongTopology
public import Nyll.ModuliOfCurves.Comparison.IntegralLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# Properness of integral morphisms on affine points

Apply the compactness estimate to the affine coordinate rings.
The limiting ring homomorphism defines a rational point of the source
above the prescribed rational point of the target.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open Filter Opposite
open scoped Topology

universe u

namespace Point

variable {k : Type u} {X Y : Scheme.{u}}

/-- Realize a ring homomorphism at a rational point of the affine scheme. -/
theorem exists_hom [Field k] [IsAffine Y] (e : Γ(Y, ⊤) →+* k) :
    ∃ p : Spec (.of k) ⟶ Y, p.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom = CommRingCat.ofHom e := by
  let a : Γ(Y, ⊤) ⟶ Γ(Spec (.of k), ⊤) := CommRingCat.ofHom e ≫ (Scheme.ΓSpecIso (.of k)).inv
  let q : Spec (.of k) ⟶ Spec Γ(Y, ⊤) :=
    (ΓSpec.adjunction.homEquiv (Spec (.of k)) (op Γ(Y, ⊤))) a.op
  let p := q ≫ Y.isoSpec.inv
  have hp : p ≫ Y.toSpecΓ = q := by
    unfold p
    rw [Category.assoc, Scheme.isoSpec_inv_toSpecΓ]
    exact Category.comp_id q
  have h : p.appTop = a := by
    rw [← cancel_epi (Scheme.ΓSpecIso Γ(Y, ⊤)).hom, ← Scheme.toSpecΓ_appTop,
      ← Scheme.Hom.comp_appTop, hp, Scheme.toSpecΓ_appTop]
    exact ΓSpec_adjunction_homEquiv_eq a
  exact ⟨p, by rw [h]; unfold a; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- Integral morphisms over an affine base are proper on points over a
proper normed field, with the strong topology. -/
theorem properMap [NormedField k] [ProperSpace k] (r : X ⟶ Spec (.of k))
    (f : Y ⟶ X) [IsIntegralHom f] [IsAffine X] :
    IsProperMap (push f (s := r) rfl) := by
  have : IsAffine Y := isAffine_of_isAffineHom f
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_push f _, ?_⟩
  intro l x hx
  have hb (a : Γ(X, ⊤)) : Tendsto
      (fun y : Point (f ≫ r) => y.eval (f.appTop a)) l (𝓝 (x.eval a)) := by
    simpa only [eval_push] using (tendsto_iff.mp hx a)
  obtain ⟨e, he, he'⟩ := limit_of_integral f.appTop.hom x.eval
    (fun y : Point (f ≫ r) => y.eval) l hb (f.isIntegral_app ⊤ (isAffineOpen_top X))
  obtain ⟨p, hp⟩ := exists_hom e
  have h : p ≫ f = x.val := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, ← cancel_mono (Scheme.ΓSpecIso (.of k)).hom,
      Category.assoc, hp]
    exact ConcreteCategory.hom_ext _ _ (DFunLike.congr_fun he)
  let y : Point (f ≫ r) := ⟨p, by rw [← Category.assoc, h, x.over]⟩
  have hy : y.eval = e := congrArg CommRingCat.Hom.hom hp
  refine ⟨y, Point.ext h, ?_⟩
  change Tendsto id l (𝓝 y)
  exact tendsto_iff.mpr fun a => by rw [hy]; exact he' a

end Point

end Nyll.ModuliOfCurves.Comparison
