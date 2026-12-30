/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Centers

/-!
# Extending a displacement over a pushout

The chart glues to the zero map on the old space. For any compact
parameter space, the displacements glue as a map into a space of
continuous maps. This avoids any restriction on the number of cells.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped unitInterval

universe u

namespace EtaleHomotopy.Higher.Centers

open Excision

variable {m : ℕ} {A B D P : TopCat.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P}
  {b : D ⟶ P} {U : Set B} (C : Centers m t U) (sq : IsPushout t l r b)

/-- The coordinate map with target lifted to the universe of the pushout. -/
def liftRead : B ⟶ TopCat.of (ULift.{u} (Fin m → ℝ)) :=
  TopCat.ofHom (Homeomorph.ulift.symm.toContinuousMap.comp C.read)

/-- The coordinate map of the pushout, zero on the old space. -/
def readOn : C(P, Fin m → ℝ) :=
  Homeomorph.ulift.toContinuousMap.comp
    (sq.desc C.liftRead (TopCat.ofHom (ContinuousMap.const D (ULift.up 0))) (by
      refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
      exact congrArg ULift.up (C.read_zero a))).hom

theorem readOn_left (x : B) : C.readOn sq (r x) = C.read x :=
  congrArg ULift.down (ConcreteCategory.congr_hom
    (sq.inl_desc C.liftRead (TopCat.ofHom (ContinuousMap.const D (ULift.up 0))) (by
      refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
      exact congrArg ULift.up (C.read_zero a))) x)

variable {K : Type} [TopologicalSpace K] [CompactSpace K] (v : C(K, SmallVector m))

/-- The family of displacements on the attaching space. -/
def leftFamily (r : B ⟶ P) : B ⟶ TopCat.of C(K × I, P) :=
  TopCat.ofHom (ContinuousMap.curry
    (show C(B × K × I, P) from
      ⟨fun z ↦ r (C.vary (z.1, v z.2.1, z.2.2)), by fun_prop⟩))

/-- The constant family on the old space. -/
def rightFamily (K : Type) [TopologicalSpace K] [CompactSpace K] (b : D ⟶ P) :
    D ⟶ TopCat.of C(K × I, P) :=
  TopCat.ofHom (ContinuousMap.curry (b.hom.comp ContinuousMap.fst))

include sq in
theorem family_comm : t ≫ C.leftFamily v r = l ≫ rightFamily K b := by
  refine ConcreteCategory.hom_ext _ _ fun a ↦ ContinuousMap.ext fun z ↦ ?_
  change r (C.vary (t a, v z.1, z.2)) = b (l a)
  rw [C.fixed]
  exact ConcreteCategory.congr_hom sq.w a

/-- The family on the pushout, relative to the old space. -/
def family : P ⟶ TopCat.of C(K × I, P) :=
  sq.desc _ _ (C.family_comm sq v)

theorem family_left (x : B) (k : K) (s : I) :
    C.family sq v (r x) (k, s) = r (C.vary (x, v k, s)) :=
  congrArg (fun p : C(K × I, P) ↦ p (k, s))
    (ConcreteCategory.congr_hom (sq.inl_desc _ _ (C.family_comm sq v)) x)

theorem family_right (x : D) (k : K) (s : I) :
    C.family sq v (b x) (k, s) = b x :=
  congrArg (fun p : C(K × I, P) ↦ p (k, s))
    (ConcreteCategory.congr_hom (sq.inr_desc _ _ (C.family_comm sq v)) x)

theorem family_zero (x : P) (k : K) : C.family sq v x (k, 0) = x := by
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := Space.cases_point sq x
  · rw [family_left, C.zero]
  · exact C.family_right sq v a k 0

/-- At time one, the family misses all centers wherever the perturbed chart is nonzero. -/
theorem family_mem (x : P) (k : K) (h : C.readOn sq x + (v k).val ≠ 0) :
    C.family sq v x (k, 1) ∈ Space.neighborhood r b U := by
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := Space.cases_point sq x
  · rw [readOn_left] at h
    rw [family_left]
    exact Or.inr ⟨_, C.avoid _ _ h, rfl⟩
  · rw [family_right]
    exact Or.inl ⟨a, rfl⟩

end EtaleHomotopy.Higher.Centers
