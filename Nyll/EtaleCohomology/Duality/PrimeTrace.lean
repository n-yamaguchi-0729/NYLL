/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LevelPoincareDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyCountAlgClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyPointClassProof
import Nyll.EtaleCohomology.Duality.Poincare

/-!
# The prime-field trace induced from a cyclic level

We isolate the generator argument of `LevelPoincareDuality` for use
with extension by zero. Reducing a top class and including it back into
the original coefficient group multiplies it by the penultimate power
of the prime. This determines a nonzero trace at the prime level.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
open Stacks.EtaleCohomology.LevelChange

namespace EtaleCohomology.Duality

attribute [local instance] ModuleCat.hasLimitsOfSize

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} (n : ℕ)

private theorem trace_generator (j : ℕ)
    (t : Ext.{u + 1} (unitSheaf (X := X) (ℓ ^ (n + 1))) (unitSheaf (ℓ ^ (n + 1))) j →+
      ZMod (ℓ ^ (n + 1)))
    (x : Ext.{u + 1} (unitSheaf (X := X) (ℓ ^ (n + 1))) (unitSheaf (ℓ ^ (n + 1))) j) :
    let v := dvd_pow_self_of_neZero (p := ℓ) (m := n + 1)
    let e := unitSheafCoextendIso X ℓ (n + 1)
    ∃ z, Ext.transportTrace (levelTrace X v t) (Iso.refl _) e.symm z = t ((ℓ ^ n) • x) := by
  let v := dvd_pow_self_of_neZero (p := ℓ) (m := n + 1)
  let e := unitSheafCoextendIso X ℓ (n + 1)
  obtain ⟨z, hz⟩ := (LevelChange.extMap_bijective X v (unitSheaf (X := X) ℓ) j).surjective
    (x.comp (Ext.mk₀ (reduction X v)) (add_zero _))
  refine ⟨z, ?_⟩
  change levelTrace X v t ((Ext.mk₀ (𝟙 _)).comp
    (z.comp (Ext.mk₀ e.hom) (add_zero _)) (zero_add _)) = _
  rw [levelTrace_apply, Ext.mk₀_id_comp, Stacks.ExtAdjunction.extMap_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀]
  congr 1
  rw [LevelChange.extMap_apply] at hz
  rw [map_unitSheafCoextendIso_comp_torsionCounit, ← Ext.comp_assoc_of_third_deg_zero,
    hz, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    reduction_comp_inclusion X (pow_pred_mul_self ℓ (n + 1)), mk₀_nsmul, comp_nsmul,
    Ext.comp_mk₀_id, Nat.add_sub_cancel]

variable {k : Type u} [Field k] [IsAlgClosed k] (hℓ : IsUnit (ℓ : k))
    [ConnectedSpace X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (d : ℕ) [SmoothOfRelativeDimension d p]

include hℓ p

/-- An injective trace at the finite level induces an injective prime-field
trace compatible with the duality change-of-rings construction. -/
theorem exists_prime_trace
    (t : Ext.{u + 1} (unitSheaf (X := X) (ℓ ^ (n + 1))) (unitSheaf (ℓ ^ (n + 1))) (2 * d) →+
      ZMod (ℓ ^ (n + 1))) (ht : Function.Injective t) :
    let v := dvd_pow_self_of_neZero (p := ℓ) (m := n + 1)
    let e := unitSheafCoextendIso X ℓ (n + 1)
    ∃ s : Ext.{u + 1} (unitSheaf (X := X) ℓ) (unitSheaf ℓ) (2 * d) →+ ZMod ℓ,
      Function.Injective s ∧ (zmodPowEmbedding ℓ (n + 1)).comp s =
        Ext.transportTrace (levelTrace X v t) (Iso.refl _) e.symm := by
  have hp : ℓ.Prime := Fact.out
  let v := dvd_pow_self_of_neZero (p := ℓ) (m := n + 1)
  let c := unitSheafCoextendIso X ℓ (n + 1)
  let t₀ := Ext.transportTrace (levelTrace X v t) (Iso.refl _) c.symm
  obtain ⟨u⟩ := nonempty_ext_unitSheaf_top_addEquiv_zmod_pow ℓ hℓ p d n
  obtain ⟨z, hz⟩ := trace_generator n (2 * d) t (u.symm 1)
  have : Smooth p := SmoothOfRelativeDimension.smooth d p
  have : CompactSpace X := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ isCompact_univ⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := ⟨⟩
  have : IrreducibleSpace X := irreducibleSpace_of_smooth_of_connectedSpace p
  obtain ⟨-, hc⟩ := natCard_ext_unitSheaf_of_exists_isGoodTrace ℓ (Purity.localPurity k ℓ hℓ)
    (poincareDualityCore hℓ) p d
    (exists_injective_isGoodTrace hℓ (topCohomologyPointClass ℓ k hℓ) p d)
  have hn : t₀ z ≠ 0 := by
    intro h
    have hx := ht (hz.symm.trans (h.trans t.map_zero.symm))
    have he := congrArg u hx
    rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply, nsmul_eq_mul, mul_one,
      ZMod.natCast_eq_zero_iff] at he
    exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self n)).not_ge
      (Nat.le_of_dvd (pow_pos hp.pos _) he)
  have ht₀ := injective_of_natCard_eq_prime t₀ hp hc hn
  obtain ⟨s, hs⟩ := exists_comp_zmodPowEmbedding_eq ℓ (n + 1)
    (fun x => nsmul_eq_zero_of_nsmul_id (nsmul_id_unitSheaf (X := X) (N := ℓ)) x) t₀
  exact ⟨s, fun a b hab => ht₀ (by rw [← hs, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, hab]), hs⟩

end EtaleCohomology.Duality
