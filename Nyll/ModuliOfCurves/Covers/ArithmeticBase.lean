/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Arithmetic
public import Nyll.ModuliOfCurves.Stacks.SchemePoint

/-!
# The map to the absolute Galois group on a site over a field

The projection is defined on the fiber of any test category over k.
It commutes with restriction and recovers the arithmetic homomorphism
of a scheme on every test. One geometrically connected qcqs test
suffices for surjectivity at a geometric point of that test.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale (fundamentalGroupHom arithmeticFundamentalGroupHom
  arithmetic_exactSequence_of_isSepClosure)

universe u v w v' w'

variable (B : BigFppfSite.{u}) (k : Type u) [Field k] (hk : B.Contains (Spec (.of k)))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (L : Type u) [Field L] [Algebra k L] [IsSepClosure k L]

local notation "S" => Spec (CommRingCat.of k)
local notation "H" => BigFppfOver.toScheme B S hk
local notation "I₀" => Over.mk (𝟙 (B.obj hk))

/-- Identify the group at the identity test with the absolute Galois group. -/
def fieldGroup (z : Spec (.of Ω) ⟶ S) : (L ≃ₐ[k] L) ≃ₜ* Aut (fiber H I₀ z) :=
  (Monodromy.galoisAt k L z).trans (terminalEquiv H I₀ z Over.mkIdTerminal)

variable {B k hk}
variable {D : Type w} [Category.{v} D] (p : D ⥤ BigFppfOver B (Spec (.of k)) hk)
  (d : D)

local notation "r" => p ⋙ H
local notation "j" => Family.toIdentity (p.obj d)
local notation "f" => CategoryTheory.Functor.map H j

/-- The structural homomorphism at a point of the given test over the base field. -/
def arithmeticMap (z : Spec (.of Ω) ⟶ (r).obj d) : Aut (fiber r d z) →ₜ* (L ≃ₐ[k] L) :=
  (ContinuousMonoidHom.ofClass (fieldGroup B k hk L (z ≫ f)).symm).comp
    (mapToTest H p j z)

/-- Forgetting structure over k preserves the arithmetic projection. -/
theorem arithmeticMap_comp {E : Type w'} [Category.{v'} E] (y : E ⥤ D) (a : E)
    (z : Spec (.of Ω) ⟶ (r).obj (y.obj a)) (σ : Aut (fiber (y ⋙ r) a z)) :
    arithmeticMap L (y ⋙ p) a z σ =
      arithmeticMap L p (y.obj a) z (map r y a z σ) :=
  congrArg
    (fun τ => (fieldGroup B k hk L (z ≫ (p.obj (y.obj a)).hom.hom)).symm
      (continuousConjAut (transition H (Family.toIdentity (p.obj (y.obj a))) z) τ))
    (map_comp H p y a z σ)

/-- On every test this recovers the scheme arithmetic map with the same path. -/
theorem arithmeticMap_pointHom (z : Spec (.of Ω) ⟶ (r).obj d) (σ : Aut (FiniteEtale.fiber z)) :
    arithmeticMap L p d z (pointHom r d z σ) = arithmeticFundamentalGroupHom k L f z σ := by
  change (fieldGroup B k hk L (z ≫ f)).symm
    (continuousConjAut (transition H j z) (map H p d z (pointHom r d z σ))) = _
  rw [map_pointHom, transition_pointHom]
  apply (fieldGroup B k hk L (z ≫ f)).symm_apply_eq.mpr
  change _ = terminalEquiv H I₀ (z ≫ f) Over.mkIdTerminal
    (Monodromy.galoisAt k L (z ≫ f) (arithmeticFundamentalGroupHom k L f z σ))
  rw [Monodromy.galoisAt_arithmetic, terminalEquiv_apply]

variable [CompactSpace (p.obj d).left.obj] [QuasiSeparatedSpace (p.obj d).left.obj]
  [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (p.obj d).hom.hom)]
  (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (p.obj d).hom.hom)

local notation "z₀" => xi ≫ Limits.pullback.snd _ f

/-- A geometrically connected qcqs test surjects onto the arithmetic quotient. -/
theorem arithmeticMap_surjective : Function.Surjective (arithmeticMap L p d z₀) := by
  intro γ
  have he := arithmetic_exactSequence_of_isSepClosure k L (p.obj d).left.obj
    (p.obj d).hom.hom xi
  obtain ⟨σ, hσ⟩ := he.2.1 γ
  exact ⟨pointHom r d z₀ σ, (arithmeticMap_pointHom L p d z₀ σ).trans hσ⟩

/-- On the image of such a test the kernel is exactly the geometric image. -/
theorem arithmeticMap_test_kernel :
    (arithmeticMap L p d z₀).toMonoidHom.ker ⊓ (pointHom r d z₀).toMonoidHom.range =
      ((pointHom r d z₀).comp
        (fundamentalGroupHom (Limits.pullback.snd _ f) xi)).toMonoidHom.range := by
  have he : (arithmeticFundamentalGroupHom k L f z₀).toMonoidHom.ker =
      (fundamentalGroupHom (Limits.pullback.snd _ f) xi).toMonoidHom.range :=
    (arithmetic_exactSequence_of_isSepClosure k L (p.obj d).left.obj (p.obj d).hom.hom xi).2.2
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨hx, σ, rfl⟩
    have hσ : σ ∈ (arithmeticFundamentalGroupHom k L f z₀).toMonoidHom.ker :=
      (arithmeticMap_pointHom L p d z₀ σ).symm.trans hx
    rw [he] at hσ
    obtain ⟨τ, rfl⟩ := hσ
    exact ⟨τ, rfl⟩
  · rintro ⟨τ, rfl⟩
    let σ := fundamentalGroupHom (Limits.pullback.snd _ f) xi τ
    have hσ : σ ∈ (arithmeticFundamentalGroupHom k L f z₀).toMonoidHom.ker := by
      rw [he]
      exact ⟨τ, rfl⟩
    exact ⟨(arithmeticMap_pointHom L p d z₀ σ).trans hσ, σ, rfl⟩

end Nyll.ModuliOfCurves.Cover
