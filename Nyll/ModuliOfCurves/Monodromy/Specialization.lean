/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Monodromy.Arithmetic

/-!
# Specializing an outer representation to a scheme over a field

Suppose a map from the arithmetic fundamental group to a total group
lies over a given Galois homomorphism to the base group. The exactness
conditions are on the canonical map from the geometric fundamental group.
We construct the topological kernel identification and prove compatibility
of the two outer actions. The statement does not require a section of
either extension.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Monodromy

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ContinuousAut

universe u v w

variable {Q : Type v} [Group Q] [TopologicalSpace Q] [T2Space Q]
  {H : Type w} [Group H] [TopologicalSpace H]

private theorem identifyKernel {P : Type u} [Group P] [TopologicalSpace P] [CompactSpace P]
    (ρ : Q →ₜ* H) (i : P →ₜ* Q)
    (hi : Function.Injective i) (hex : ρ.toMonoidHom.ker = i.toMonoidHom.range) :
    ∃ e : P ≃ₜ* ρ.toMonoidHom.ker, ∀ y, (e y).val = i y := by
  have hm : ∀ y, i y ∈ ρ.toMonoidHom.ker := by
    intro y
    rw [hex]
    exact ⟨y, rfl⟩
  let φ := i.toMonoidHom.codRestrict ρ.toMonoidHom.ker hm
  have hb : Function.Bijective φ := by
    constructor
    · intro y z hyz
      exact hi (congrArg Subtype.val hyz)
    · intro z
      have hz : z.val ∈ i.toMonoidHom.range := hex ▸ z.property
      obtain ⟨y, hy⟩ := hz
      exact ⟨y, Subtype.ext hy⟩
  exact ⟨ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    φ (i.continuous_toFun.subtype_mk hm) hb, fun _ => rfl⟩

variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space H]
  (k L : Type u) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k))
  [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)

/-- Once the geometric group injects with the specified image, its outer
Galois action is the restriction along the given map to the base group.
The equivalence in this statement is required to induce the original map. -/
theorem geometricOuterAction_specialization
    (ρ : Q →ₜ* H) (hρ : Function.Surjective ρ)
    (j : Aut (fiber (xi ≫ Limits.pullback.snd _ f)) →ₜ* Q)
    (r : (L ≃ₐ[k] L) →ₜ* H)
    (hsq : ∀ y, ρ (j y) = r (arithmeticFundamentalGroupHom k L f
      (xi ≫ Limits.pullback.snd _ f) y))
    (hi : Function.Injective (j.comp (fundamentalGroupHom (Limits.pullback.snd _ f) xi)))
    (hex : ρ.toMonoidHom.ker =
      (j.comp (fundamentalGroupHom (Limits.pullback.snd _ f) xi)).toMonoidHom.range) :
    let _ : CompactSpace ρ.toMonoidHom.ker :=
      (ContinuousMonoidHom.isClosed_ker ρ).isClosedEmbedding_subtypeVal.compactSpace
    ∃ e : Aut (fiber xi) ≃ₜ* ρ.toMonoidHom.ker,
      (∀ y, (e y).val = j (fundamentalGroupHom (Limits.pullback.snd _ f) xi y)) ∧
      ∀ γ, outerCongr e (geometricOuterAction k L X f xi γ) =
        quotientOuterAction ρ hρ (r γ) := by
  intro hker
  let : IsSepClosed L := IsSepClosure.sep_closed k
  let : ConnectedSpace X := connectedSpace_of_connected_constantField k L f
  let : T2Space (L ≃ₐ[k] L) := krullTopology_t2
  let i := fundamentalGroupHom (Limits.pullback.snd _ f) xi
  let a := arithmeticFundamentalGroupHom k L f (xi ≫ Limits.pullback.snd _ f)
  let : CompactSpace a.toMonoidHom.ker :=
    (ContinuousMonoidHom.isClosed_ker a).isClosedEmbedding_subtypeVal.compactSpace
  let E := geometricFundamentalGroupKernelEquiv k L X f xi
  have ha : Function.Surjective a := (arithmetic_exactSequence_of_isSepClosure k L X f xi).2.1
  obtain ⟨d, hd⟩ := identifyKernel ρ (j.comp i) hi hex
  refine ⟨d, hd, fun γ => ?_⟩
  change outerCongr d (outerCongr E.symm (quotientOuterAction a ha γ)) = _
  rw [outerCongr_trans]
  refine outerAction_natural a ρ ha hρ j r hsq _ ?_ γ
  intro z
  obtain ⟨y, rfl⟩ := E.surjective z
  rw [ContinuousMulEquiv.trans_apply, E.symm_apply_apply]
  exact hd y

end Nyll.ModuliOfCurves.Monodromy
