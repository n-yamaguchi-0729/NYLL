/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderExact

/-!
# Comparing two kernel sequences of relative cochains

Commutative squares on the three pairs give a map of the kernel
sequences once the unrestricted cochain maps commute.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace EtaleHomotopy.LocalSystem

variable {A B C X Y A' B' C' X' Y' : SSet.{u}} (M : LocalSystem X Ab.{u})
  {j : A ⟶ X} {k : B ⟶ X} {L : LocalSystem Y Ab.{u}} {i : C ⟶ Y}
  {j' : A' ⟶ X'} {k' : B' ⟶ X'} {i' : C' ⟶ Y'}
  {a : A' ⟶ A} {b : B' ⟶ B} {c : C' ⟶ C} {f : X' ⟶ X} {g : Y' ⟶ Y}
  (s : CommSq a j' j f) (t : CommSq b k' k f) (r : CommSq c i' i g)
  (p : M.normalizedCochains ⟶ L.normalizedCochains)
  (p' : (M.pullback f).normalizedCochains ⟶ (L.pullback g).normalizedCochains)
  (h : ∀ n, ∀ x ∈ M.relativeGroup k n, p.f n x ∈ L.relativeGroup i n)
  (h' : ∀ n, ∀ x ∈ (M.pullback f).relativeGroup k' n, p'.f n x ∈ (L.pullback g).relativeGroup i' n)
  (w : M.restrictNormalized f ≫ p' = p ≫ L.restrictNormalized g)

include w in
theorem relativeCochainsMap_naturality :
    M.relativePull t ≫ (M.pullback f).relativeCochainsMap k' i' p' h' =
      M.relativeCochainsMap k i p h ≫ L.relativePull r := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun v ↦ ?_
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (congrArg (fun l ↦ l.f n) w) v.val

/-- The induced map of the two kernel sequences. -/
def relativeKernelSequencePull
    (e : ∀ n v, v ∈ M.relativeGroup j n ↔ v ∈ M.relativeGroup k n ∧ p.f n v = 0)
    (e' : ∀ n v, v ∈ (M.pullback f).relativeGroup j' n ↔
      v ∈ (M.pullback f).relativeGroup k' n ∧ p'.f n v = 0) :
    M.relativeKernelSequence j k i p h e ⟶
      (M.pullback f).relativeKernelSequence j' k' i' p' h' e' :=
  ShortComplex.homMk (M.relativePull s) (M.relativePull t) (L.relativePull r)
    rfl (M.relativeCochainsMap_naturality t r p p' h h' w)

end EtaleHomotopy.LocalSystem
