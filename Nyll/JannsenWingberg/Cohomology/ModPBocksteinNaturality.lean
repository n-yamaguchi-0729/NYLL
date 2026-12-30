/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModPBockstein
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction
import Nyll.GaloisCohomology.ProP.H2CocycleExtensionLinearLifts
import Nyll.GaloisCohomology.ProP.H2CocycleExtensionPullback

/-! # Restriction naturality and the marked scalar Bockstein -/

public section

namespace JannsenWingberg

open CategoryTheory ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle

universe u

variable (p : ℕ) [Fact p.Prime]
variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H]

omit [LocallyCompactSpace G] in
/-- Pullback along a continuous homomorphism commutes with the ordinary Bockstein. -/
theorem modPBockstein_restriction (f : H →ₜ* G)
    (a : ContinuousH1ZMod (p := p) (G := G)) :
    (continuousCohomologyZModPMapLifted p f 2).hom (modPBockstein p a) =
      modPBockstein p (continuousH1ZModRestriction (p := p) f a) := by
  let y := pulledBackH2Cocycle f (modPBocksteinCocycle p a)
  let y' := modPBocksteinCocycle p (continuousH1ZModRestriction (p := p) f a)
  let z := y - y'
  have hNorm (g h : H) : normalizedCocycle y g h = normalizedCocycle y' g h := by
    apply ULift.ext
    dsimp only [y, y']
    rw [normalizedCocycle_pulledBackH2Cocycle, normalizedCocycle_modPBocksteinCocycle,
      normalizedCocycle_modPBocksteinCocycle]
    rfl
  have hz (g h : H) : normalizedCocycle z g h = 0 := by
    have he : z + y' = y := sub_add_cancel _ _
    have he' := congrArg (fun c => normalizedCocycle c g h) he
    rw [normalizedCocycle_add, hNorm] at he'
    exact add_right_cancel (he'.trans (zero_add _).symm)
  let s : H →ₜ* H2CocycleExtension z :=
    { toMonoidHom := MonoidHom.mk' (fun g => ⟨0, g⟩) (by
        intro g h
        apply H2CocycleExtension.ext
        · change 0 = 0 + 0 + normalizedCocycle z g h
          rw [hz, add_zero, add_zero]
        · rfl)
      continuous_toFun :=
        (H2CocycleExtension.toProdHomeomorph z).symm.continuous.comp
          (continuous_const.prodMk continuous_id) }
  have h := H2CocycleExtension.π_eq_zero_of_section z s (ContinuousMonoidHom.ext fun _ => rfl)
  change ContinuousCohomology.π (trivialZModPLifted p H) 2 (y - y') = 0 at h
  rw [map_sub, sub_eq_zero] at h
  exact (pulledBackH2Cocycle_π f (modPBocksteinCocycle p a)).symm.trans h

attribute [local instance] continuousH1ZModModule

local notation "V" => ContinuousH1ZMod (p := p) (G := G)
local notation "C₂" => continuousCohomologyZModPLifted p G 2

/-- If a normalized cup pair transforms by a scalar, then the scalarized Bockstein
transforms by the same scalar. -/
theorem scalarizedModPBockstein_restriction_of_cup (f : G →ₜ* G) (tr : C₂ ≃+ ZMod p)
    (w ν : V) (a : ZMod p)
    (hOne : tr (continuousH1CupProductLifted (p := p) (G := G) w ν) = 1)
    (hCup : tr (continuousH1CupProductLifted (p := p) (G := G)
      (continuousH1ZModRestriction (p := p) f w) (continuousH1ZModRestriction (p := p) f ν)) = a)
    (x : V) :
    tr (modPBockstein p (continuousH1ZModRestriction (p := p) f x)) =
      a * tr (modPBockstein p x) := by
  let d : C₂ →+ C₂ := (continuousCohomologyZModPMapLifted p f 2).hom.toLinearMap.toAddMonoidHom
  let r : ZMod p →ₗ[ZMod p] ZMod p :=
    (tr.toAddMonoidHom.comp (d.comp tr.symm.toAddMonoidHom)).toZModLinearMap p
  have hr (z : C₂) : r (tr z) = tr (d z) := by
    change tr (d (tr.symm (tr z))) = _
    rw [tr.symm_apply_apply]
  have hr₁ : r 1 = a := by
    rw [← hOne, hr]
    exact (congrArg tr (continuousCohomologyZModPMapLifted_continuousH1Cup f w ν)).trans hCup
  calc
    _ = tr (d (modPBockstein p x)) := congrArg tr (modPBockstein_restriction p f x).symm
    _ = r (tr (modPBockstein p x)) := (hr _).symm
    _ = r (tr (modPBockstein p x) • (1 : ZMod p)) := by rw [smul_eq_mul, mul_one]
    _ = a * tr (modPBockstein p x) := by rw [map_smul, hr₁, smul_eq_mul, mul_comm]

end JannsenWingberg
