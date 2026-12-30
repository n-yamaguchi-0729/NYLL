/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.PrimePowerMapContinuity
public import Nyll.ProCGroups.Abelian.FullTateRestriction

/-! # Restricting the full Tate family to its original prime-power coordinates -/

@[expose] public section

noncomputable section

universe u v

namespace ProCGroups.FullTateModule

variable (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M]

/-- Restrict the actual full family to the original prime-power Tate module. -/
def toPrimePower : FullTateModule M →+ TateModule p M :=
  let p₀ : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  (TateModule.restrictedEquiv p₀ M (Fact.out : p.Prime).two_le).symm.toAddMonoidHom.comp
    (restrict M (Submonoid.powers p₀))

/-- Restriction reads the actual points at the powers of the specified prime. -/
theorem toPrimePower_proj (x : FullTateModule M) (n : ℕ) :
    TateModule.proj p M n (toPrimePower p M x) =
      evaluation M ((⟨p, (Fact.out : p.Prime).pos⟩ : ℕ+) ^ n) x := by
  let p₀ : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  let E := TateModule.restrictedEquiv p₀ M (Fact.out : p.Prime).two_le
  have h := TateModule.evaluation_restrictedEquiv p₀ M (Fact.out : p.Prime).two_le
    (toPrimePower p M x) n
  change RestrictedTateModule.evaluation M _ (Submonoid.pow p₀ n)
    (E (E.symm (restrict M (Submonoid.powers p₀) x))) = _ at h
  rw [E.apply_symm_apply] at h
  exact h.symm

/-- The inverse-limit topologies make the same restriction continuous. -/
theorem continuous_toPrimePower : Continuous (toPrimePower p M) :=
  let p₀ : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  (TateModule.restrictedHomeomorph M p).symm.continuous.comp
    (continuous_restrict M (Submonoid.powers p₀))

/-- Restriction commutes with the actual maps on torsion points. -/
theorem toPrimePower_map {N : Type v} [AddCommGroup N] (f : M →+ N) (x : FullTateModule M) :
    toPrimePower p N (map f x) = TateModule.map p f (toPrimePower p M x) := by
  apply Subtype.ext
  funext n
  change TateModule.proj p N n (toPrimePower p N (map f x)) =
    f (TateModule.proj p M n (toPrimePower p M x))
  rw [toPrimePower_proj, toPrimePower_proj]
  rfl

end ProCGroups.FullTateModule
