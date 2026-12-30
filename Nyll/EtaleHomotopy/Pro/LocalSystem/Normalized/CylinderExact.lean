/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderRestriction

/-!
# A short exact sequence of relative cochains

For a restriction map between two pairs, assume the kernel is cut out
by vanishing on a larger subspace, as in the cylinder with both ends.
Degreewise extension then yields a short exact sequence of complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace EtaleHomotopy.LocalSystem

variable {A B C X Y : SSet.{u}} (M : LocalSystem X Ab.{u}) (j : A ⟶ X) (k : B ⟶ X)
  {L : LocalSystem Y Ab.{u}} (i : C ⟶ Y) (p : M.normalizedCochains ⟶ L.normalizedCochains)
  (h : ∀ n, ∀ x ∈ M.relativeGroup k n, p.f n x ∈ L.relativeGroup i n)
  (e : ∀ n v, v ∈ M.relativeGroup j n ↔ v ∈ M.relativeGroup k n ∧ p.f n v = 0)

/-- The short complex representing restriction with its relative kernel. -/
def relativeKernelSequence : ShortComplex (CochainComplex Ab.{u} ℕ) :=
  ShortComplex.mk (M.relativeCochainsMap j (M := M) k (𝟙 _)
    (fun n v t ↦ ((e n v).mp t).1)) (M.relativeCochainsMap k (M := L) i p h) (by
      apply HomologicalComplex.Hom.ext
      funext n
      refine ConcreteCategory.hom_ext _ _ fun v ↦ ?_
      apply Subtype.ext
      exact ((e n _).mp v.property).2)

theorem relativeKernelSequence_shortExact
    (hs : ∀ n, ∀ v : (L.relativeCochains i).X n, ∃ x ∈ M.relativeGroup k n, p.f n x = v.val) :
    (M.relativeKernelSequence j k i p h e).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine {
    exact := (ShortComplex.ab_exact_iff _).mpr ?_
    mono_f := (AddCommGrpCat.mono_iff_injective _).mpr ?_
    epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr ?_ }
  · intro x hx
    have t : p.f n x.val = 0 :=
      congrArg (fun v : (L.relativeCochains i).X n ↦ v.val) hx
    exact ⟨⟨x.val, (e n x.val).mpr ⟨x.property, t⟩⟩, rfl⟩
  · intro x y hh
    apply Subtype.ext
    exact congrArg (fun v : (M.relativeCochains k).X n ↦ v.val) hh
  · intro v
    obtain ⟨x, hx, ex⟩ := hs n v
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    exact ex

end EtaleHomotopy.LocalSystem
