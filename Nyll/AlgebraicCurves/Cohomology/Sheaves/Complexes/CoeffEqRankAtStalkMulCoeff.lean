/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.SheafEulerPolynomialTwistTensorPowEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.CoherentQuasicoherentSupportedInPushforwardUnit
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteProper
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Support

/-! # Leading coefficients and generic rank

Subtract the rank multiple of the structure sheaf sequence before applying
dévissage. The remainder is additive and takes values in the subgroup of
polynomial sequences of degree strictly below the dimension bound.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Polynomial
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.OModulePresheaf

open Scheme.Modules (toOModulePresheaf)

namespace EulerBounds

private theorem generic_rank {A : Type u} [CommRing A] [IsDomain A]
    (p : PrimeSpectrum A) (hp : p.asIdeal = ⊥) (M : Type u) [AddCommGroup M] [Module A M] :
    Module.rankAtStalk (R := A) M p = Module.finrank A M := by
  have regular : p.asIdeal.primeCompl ≤ nonZeroDivisors A := by
    obtain ⟨I, hi⟩ := p
    change I = ⊥ at hp
    subst I
    exact Ideal.primeCompl_bot.le
  unfold Module.rankAtStalk
  rw [IsLocalization.finrank_eq (Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl regular]
  exact IsLocalizedModule.finrank_eq _ (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) regular

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k))
  (K : V.OrderedAffineCover) (L : V.Modules) (U : V.affineOpens)

private def residual (G : OModulePresheaf π) : ℕ → ℤ :=
  values K L G - Module.finrank Γ(V, U.val) (G.obj U.val) • values K L (unit π)

private theorem stable [IsProper π] [IsIntegral V] [Nonempty U.val]
    (l : Scheme.Modules.IsInvertible L) (d : ℕ) :
    ClosedUnderSES (fun G => residual π K L U G ∈ sequences d) := by
  rintro A B D ⟨S⟩ ac aq bc bq dc dq
  have add : values K L B = values K L A + values K L D :=
    funext (eulerChar_twist_add π K L l.exists_trivialization S ac aq bc bq dc dq)
  have rank : Module.finrank Γ(V, U.val) (B.obj U.val) =
      Module.finrank Γ(V, U.val) (A.obj U.val) + Module.finrank Γ(V, U.val) (D.obj U.val) := by
    have := bc U
    have eq : Function.Exact (S.inc.appSections U) (S.proj.appSections U) :=
      show Function.Exact (S.inc.app U) (S.proj.app U) from LinearMap.exact_iff.mpr (S.exact U).symm
    rw [← (S.proj.appSections U).finrank_range_add_finrank_ker, eq.linearMap_ker_eq,
      LinearMap.finrank_range_of_inj (show Function.Injective (S.inc.appSections U) from
        S.injective U),
      LinearMap.range_eq_top.mpr (show Function.Surjective (S.proj.appSections U) from
        S.surjective U),
      finrank_top, add_comm]
  have balance : residual π K L U B = residual π K L U A + residual π K L U D := by
    unfold residual
    rw [rank, add_nsmul, add, add_sub_add_comm]
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · dsimp only
    rw [balance]
    exact (sequences d).add_mem a b
  · have h := (sequences d).sub_mem b a
    rwa [balance, add_sub_cancel_left] at h
  · have h := (sequences d).sub_mem a b
    rwa [balance, add_sub_cancel_right] at h

private theorem top [IsProper π] [IsIntegral V] [Nonempty U.val]
    {Z : Scheme.{u}} (i : Z ⟶ V) [IsIso i] :
    residual π K L U (pushforwardUnit π i) = 0 := by
  let a := (scalarAction (pushforwardUnit π i) (fun W => (1 : Γ(Z, i ⁻¹ᵁ W)))
    (fun {W W'} h => map_one (Z.presheaf.map (homOfLE (i.preimage_mono h)).op).hom)).toAffHom
  have bij (W : V.affineOpens) : Function.Bijective (a.app W) := by
    have eq : ⇑(a.app W) = ⇑(i.appLE W.val _ le_rfl).hom :=
      funext fun x => mul_one ((i.appLE W.val _ le_rfl).hom x)
    rw [eq, Scheme.Hom.appLE_eq_app]
    exact ConcreteCategory.bijective_of_isIso _
  let E : Γ(V, U.val) ≃ₗ[Γ(V, U.val)] (pushforwardUnit π i).obj U.val :=
    LinearEquiv.ofBijective (a.appSections U) (bij U)
  unfold residual
  rw [← E.finrank_eq, Module.finrank_self, one_smul, sub_eq_zero]
  symm
  funext n
  let b := AffHom.id (toOModulePresheaf π (L.tensorPow n))
  exact eulerChar_eq_of_bijective π K (a.tensorMap b)
    (fun W => a.tensorMap_bijective b W (bij W) Function.bijective_id)

private theorem supported [IsIntegral V] [Nonempty U.val] (p : PrimeSpectrum Γ(V, U.val))
    (hp : p.asIdeal = ⊥) (Y : Closeds V) (proper : Y ≠ ⊤) (G : OModulePresheaf π)
    (q : G.IsQuasicoherent) (s : G.SupportedIn Y) :
    Module.finrank Γ(V, U.val) (G.obj U.val) = 0 := by
  have complement : ((Y : Set V)ᶜ).Nonempty :=
    Set.nonempty_compl.mpr fun eq => proper (Closeds.ext eq)
  obtain ⟨x, hx, hy⟩ := nonempty_preirreducible_inter U.val.isOpen Y.isClosed.isOpen_compl
    (Set.nonempty_coe_sort.mp (inferInstance : Nonempty U.val)) complement
  obtain ⟨a, le, ha⟩ := U.property.exists_basicOpen_le (V := U.val ⊓ Y.compl) ⟨x, hx, hy⟩ hx
  have := s ⟨_, U.property.basicOpen a⟩ (Set.eq_empty_iff_forall_notMem.mpr
    fun _ h => (le h.1).2 h.2)
  let := chartModule U a G
  have := q.localized U a
  have empty : Subsingleton (LocalizedModule.Away a (G.obj U.val)) :=
    (IsLocalizedModule.iso (.powers a) (chartRes U a G)).injective.subsingleton
  have outside : p ∉ Module.support Γ(V, U.val) (G.obj U.val) := by
    intro mem
    have van := LocalizedModule.subsingleton_iff_support_subset.mp empty mem (Set.mem_singleton a)
    rw [hp] at van
    rw [show a = 0 from van, Scheme.basicOpen_zero] at ha
    exact ha
  have := Module.notMem_support_iff.mp outside
  rw [← generic_rank p hp]
  exact Module.finrank_zero_of_subsingleton

private theorem residual_bound [IsProper π] [IsIntegral V] [Nonempty U.val]
    (p : PrimeSpectrum Γ(V, U.val)) (hp : p.asIdeal = ⊥) (l : Scheme.Modules.IsInvertible L)
    (d : ℕ) (hd : topologicalKrullDim V ≤ d) (G : OModulePresheaf π)
    (c : G.IsCoherent) (q : G.IsQuasicoherent) : residual π K L U G ∈ sequences d := by
  refine forall_coherent_of_forall_integral π (fun _ H => residual π K L U H ∈ sequences d)
    ?_ (fun _ _ _ _ h => h) (fun _ => stable π K L U l d) ?_ ⊤ G c q G.supportedIn_univ
  · intro Y H h
    have := h U
    have z : values K L H = 0 := by
      funext n
      refine eulerChar_eq_zero_of_subsingleton _ K fun W => ?_
      have := h W
      exact inferInstanceAs (Subsingleton (H.obj W.val ⊗[Γ(V, W.val)] Γ(L.tensorPow n, W.val)))
    rw [residual, z, Module.finrank_zero_of_subsingleton, zero_smul, sub_zero]
    exact (sequences d).zero_mem
  · intro Y _ _ _
    let i := (Scheme.IdealSheafData.vanishingIdeal Y).subschemeι
    by_cases eq : Y = ⊤
    · have : IsIso i :=
        (Scheme.isIso_subschemeι_iff_eq_bot (Scheme.IdealSheafData.vanishingIdeal Y)).mpr
        (by rw [eq, Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot])
      rw [top π K L U i]
      exact (sequences d).zero_mem
    · obtain ⟨a, b, t⟩ := isCoherent_isQuasicoherent_supportedIn_pushforwardUnit π i
      have supp : (pushforwardUnit π i).SupportedIn Y := by
        have image : (⟨Set.range i.base, i.isClosedEmbedding.isClosed_range⟩ : Closeds V) = Y :=
          Closeds.ext ((Scheme.IdealSheafData.range_subschemeι _).trans
            (Scheme.IdealSheafData.coe_support_vanishingIdeal Y))
        rwa [image] at t
      have drop := (IrreducibleSpace.isIrreducible_univ
        V).topologicalKrullDim_add_one_le_of_isClosed_of_ne
        Y.isClosed (Set.subset_univ _) (fun e => eq (Closeds.ext e))
      have lt : topologicalKrullDim Y < d := ENat.WithBot.add_one_le_natCast_iff.mp
        (drop.trans ((topologicalKrullDim_subspace_le V _).trans hd))
      rw [residual, supported π U p hp Y eq _ b supp, zero_smul, sub_zero]
      exact dimension π K L l Y _ a b supp d lt

end EulerBounds

open EulerBounds

theorem coeff_eq_rankAtStalk_mul_coeff_of_forall_eulerChar_twist_tensorPow_eq
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π] [IsIntegral V]
    (K : V.OrderedAffineCover) (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (d : ℕ) (hd : topologicalKrullDim V ≤ d)
    (q : Polynomial ℚ)
    (hq : ∀ m : ℕ, ((toOModulePresheaf π (L.tensorPow m)).eulerChar K : ℚ) = q.eval (m : ℚ))
    (F : OModulePresheaf π) (hc : F.IsCoherent) (hqc : F.IsQuasicoherent)
    (p : Polynomial ℚ)
    (hp : ∀ m : ℕ, ((F.twist (L.tensorPow m)).eulerChar K : ℚ) = p.eval (m : ℚ))
    (U₀ : V.affineOpens) (𝔭 : PrimeSpectrum Γ(V, U₀.val)) (h𝔭 : 𝔭.asIdeal = ⊥) :
    p.coeff d = (Module.rankAtStalk (R := Γ(V, U₀.val)) (F.obj U₀.val) 𝔭 : ℚ) * q.coeff d := by
  have : Nonempty U₀.val := by
    by_contra empty
    have bot : U₀.val = ⊥ := bot_unique fun x h => False.elim (empty ⟨⟨x, h⟩⟩)
    have : Subsingleton Γ(V, U₀.val) := by rw [bot]; infer_instance
    exact 𝔭.isPrime.ne_top (Subsingleton.elim _ _)
  obtain ⟨r, deg, ev⟩ := residual_bound π K L U₀ 𝔭 h𝔭 ⟨hL⟩ d hd F hc hqc
  have eq : p - C (Module.finrank Γ(V, U₀.val) (F.obj U₀.val) : ℚ) * q = r := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨n, rfl⟩
    have unitEq : values K L (unit π) n =
        (toOModulePresheaf π (L.tensorPow n)).eulerChar K :=
      eulerChar_eq_of_bijective π K (tensorLeftUnit _).toAffHom
        (fun W => tensorLeftUnit_bijective _ W.val)
    change (p - C _ * q).eval (n : ℚ) = r.eval (n : ℚ)
    rw [eval_sub, eval_mul, eval_C, ← hp, ← hq, ← ev]
    change (values K L F n : ℚ) - _ * _ = _
    rw [EulerBounds.residual, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, unitEq, Int.cast_sub,
      Int.cast_mul, Int.cast_natCast]
  have vanish : r.coeff d = 0 := Polynomial.coeff_eq_zero_of_degree_lt deg
  rw [← eq, coeff_sub, coeff_C_mul, sub_eq_zero] at vanish
  rw [generic_rank 𝔭 h𝔭]
  exact vanish

end AlgebraicGeometry.OModulePresheaf
