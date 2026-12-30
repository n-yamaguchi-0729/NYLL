/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.Split
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.Shift

/-!
# Naturality of dimension shifting

Pulling back a fiberwise splitting produces a fiberwise splitting,
so that both rows of the comparison admit long exact sequences.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex

universe u s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{u} A] [Abelian A] [HasProducts.{u} A]
  {L B Q : LocalSystem X A} (e : L ⟶ B) (p : B ⟶ Q)
  (h : ∀ z, e.hom.app z ≫ p.hom.app z = 0) (f : Y ⟶ X)

@[reassoc]
theorem pullCochains_change :
    changeCochains e ≫ B.pullCochains f =
      L.pullCochains f ≫ changeCochains ((pullbackFunctor A f).map e) := by
  unfold changeCochains pullCochains
  erw [← Functor.map_comp, ← Functor.map_comp, pull_change]
  rfl

/-- Pull back a cochain sequence, retaining the induced map from the original one. -/
def pullSequence : cochainsSequence e p h ⟶
    cochainsSequence ((pullbackFunctor A f).map e) ((pullbackFunctor A f).map p)
      (fun z ↦ h (f.mapElements.op.obj z)) :=
  ShortComplex.homMk (L.pullCochains f) (B.pullCochains f) (Q.pullCochains f)
    (pullCochains_change e f).symm (pullCochains_change p f).symm

variable (split : ∀ z, (ShortComplex.mk _ _ (h z)).Splitting)

include split in
/-- Injectivity of pullback in degree `n` from a sequence of coefficients. -/
theorem mono_pullCochains (n : ℕ) (m : Mono (homologyMap (B.pullCochains f) n))
    (prev : ∀ i, i + 1 = n →
      Epi (homologyMap (B.pullCochains f) i) ∧ Mono (homologyMap (Q.pullCochains f) i)) :
    Mono (homologyMap (L.pullCochains f) n) :=
  mono_left_cohomology (pullSequence e p h f) (shortExact_cochainsSequence e p h split)
    (shortExact_cochainsSequence _ _ _ (fun z ↦ split (f.mapElements.op.obj z))) n m prev

include split in
/-- Surjectivity of pullback in degree `n` from a sequence of coefficients. -/
theorem epi_pullCochains (n : ℕ) (m : Epi (homologyMap (B.pullCochains f) n))
    (q : Mono (homologyMap (Q.pullCochains f) n))
    (prev : ∀ i, i + 1 = n → Epi (homologyMap (Q.pullCochains f) i)) :
    Epi (homologyMap (L.pullCochains f) n) :=
  epi_left_cohomology (pullSequence e p h f) (shortExact_cochainsSequence e p h split)
    (shortExact_cochainsSequence _ _ _ (fun z ↦ split (f.mapElements.op.obj z))) n m q prev

end EtaleHomotopy.LocalSystem
