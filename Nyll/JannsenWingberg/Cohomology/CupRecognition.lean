/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction

/-! # Recognition of a degree-two pullback by an actual cup product -/

public section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP

universe u

variable {p : ℕ} [Fact p.Prime]
  {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Surjectivity on continuous characters and a nonzero source cup product detect the
pullback of a finite degree-two cohomology group of dimension at most one. -/
theorem injective_H2_pullback_of_cup (f : H →ₜ* G)
    (h₁ : Function.Surjective (continuousH1ZModRestriction (p := p) f))
    (hFin : Finite (continuousCohomologyZModPLifted p G 2))
    (h₂ : Module.finrank (ZMod p) (continuousCohomologyZModPLifted p G 2) ≤ 1)
    (hCup : ∃ a b : ContinuousH1ZMod (p := p) (G := H),
      continuousH1CupProductLifted (p := p) (G := H) a b ≠ 0) :
    Function.Injective (continuousCohomologyZModPMapLifted p f 2).hom := by
  obtain ⟨a, b, hab⟩ := hCup
  obtain ⟨a', ha⟩ := h₁ a
  obtain ⟨b', hb⟩ := h₁ b
  let z := continuousH1CupProductLifted (p := p) (G := G) a' b'
  let F := (continuousCohomologyZModPMapLifted p f 2).hom.toLinearMap
  have hFz : F z ≠ 0 := by
    change (continuousCohomologyZModPMapLifted p f 2).hom
      (continuousH1CupProductLifted (p := p) (G := G) a' b') ≠ 0
    rwa [continuousCohomologyZModPMapLifted_continuousH1Cup, ha, hb]
  have hz : z ≠ 0 := fun h => hFz (h ▸ map_zero F)
  let : Finite (continuousCohomologyZModPLifted p G 2) := hFin
  let : Module.Finite (ZMod p) (continuousCohomologyZModPLifted p G 2) :=
    Module.Finite.of_finite
  have hPos : 0 < Module.finrank (ZMod p) (continuousCohomologyZModPLifted p G 2) :=
    (Module.finrank_pos_iff_of_free (ZMod p) (continuousCohomologyZModPLifted p G 2)).mpr ⟨z, 0, hz⟩
  have hRank : Module.finrank (ZMod p) (continuousCohomologyZModPLifted p G 2) = 1 :=
    Nat.le_antisymm h₂ hPos
  change Function.Injective F
  intro x y hxy
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one (K := ZMod p) hRank hz x
  obtain ⟨d, rfl⟩ := exists_smul_eq_of_finrank_eq_one (K := ZMod p) hRank hz y
  rw [map_smul, map_smul] at hxy
  rw [smul_left_injective _ hFz hxy]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- Surjectivity of pullback is the same for multiplicative and additive notation
for mod-`p` characters. -/
theorem surjective_H1_of_surjective_characters (f : H →ₜ* G)
    (h : Function.Surjective (fun b : G →ₜ* Multiplicative (ZMod p) => b.comp f)) :
    Function.Surjective (continuousH1ZModRestriction (p := p) f) := by
  intro a
  let aM : H →ₜ* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (a (Additive.ofMul x))
      map_one' := a.map_zero
      map_mul' := fun x y => a.map_add (Additive.ofMul x) (Additive.ofMul y)
      continuous_toFun := a.continuous_toFun }
  obtain ⟨b, hb⟩ := h aM
  let bA : ContinuousH1ZMod (p := p) (G := G) :=
    { toFun := fun x => (b x.toMul).toAdd
      map_zero' := b.map_one
      map_add' := fun x y => b.map_mul x.toMul y.toMul
      continuous_toFun := b.continuous_toFun }
  refine ⟨bA, ContinuousAddMonoidHom.ext fun x => ?_⟩
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hb x.toMul)

end JannsenWingberg
