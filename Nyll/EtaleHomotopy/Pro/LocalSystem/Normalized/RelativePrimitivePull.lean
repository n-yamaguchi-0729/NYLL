/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativePrimitive
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeVanishing

/-!
# Naturality of the obstruction with prescribed boundary values

Extension by zero need not commute with a map of pairs. Its two possible
pullbacks differ by a relative cochain, so the obstruction class is
nevertheless natural for every commutative square.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace EtaleHomotopy.LocalSystem

variable {A X A' X' : SSet.{u}} (L : LocalSystem X Ab.{u}) {n : ℕ}

/-- Relative cocycles differing by a relative coboundary represent the same class. -/
theorem relativeClass_eq_of_d (i : A ⟶ X) (u v : (L.relativeCochains i).X (n + 1))
    (hu : (L.relativeCochains i).d (n + 1) (n + 2) u = 0)
    (hv : (L.relativeCochains i).d (n + 1) (n + 2) v = 0)
    (w : (L.relativeCochains i).X n) (hw : (L.relativeCochains i).d n (n + 1) w = u - v) :
    L.relativeClass i u hu = L.relativeClass i v hv := by
  let D := L.relativeCochains i
  apply (AddCommGrpCat.mono_iff_injective (D.homologyι (n + 1))).mp inferInstance
  erw [relativeClass_homologyι, relativeClass_homologyι, ← sub_eq_zero, ← map_sub, ← hw]
  exact ConcreteCategory.congr_hom (D.d_pOpcycles n (n + 1)) w

variable {i : A ⟶ X} {i' : A' ⟶ X'} {a : A' ⟶ A} {b : X' ⟶ X}
  (s : CommSq a i' i b) (z : L.normalizedCocycles (n + 1))
  (v : (L.pullback i).normalizedCochains.X n)
  (hv : (L.pullback i).normalizedCochains.d n (n + 1) v =
    (L.restrictNormalized i).f (n + 1) z.val)

include hv in
/-- The pulled-back primitive gives compatible boundary data on the second pair. -/
theorem relativePrimitive_pull :
    ((L.pullback b).pullback i').normalizedCochains.d n (n + 1)
      ((normalizedCochainsMap (L.pullAlong a s.w)).f n v) =
      ((L.pullback b).restrictNormalized i').f (n + 1)
        (normalizedCocycleMap (L.pull b) (n + 1) z).val := by
  let F := normalizedCochainsMap (L.pullAlong a s.w)
  have e := congrArg (fun k ↦ k.f (n + 1)) (L.restrictNormalized_square s)
  exact (ConcreteCategory.congr_hom (F.comm n (n + 1)) v).trans
    ((congrArg (F.f (n + 1)) hv).trans (ConcreteCategory.congr_hom e.symm z.val))

variable [Mono i] [Mono i']

/-- The relative obstruction class is natural for a map of pairs. -/
theorem relativePrimitiveObstruction_naturality :
    L.relativeCohomologyPull s (n + 1) (L.relativePrimitiveObstruction i z v hv) =
      (L.pullback b).relativePrimitiveObstruction i' (normalizedCocycleMap (L.pull b) _ z)
        ((normalizedCochainsMap (L.pullAlong a s.w)).f n v)
        (L.relativePrimitive_pull s z v hv) := by
  let M := L.pullback b
  let F := L.restrictNormalized b
  let G := normalizedCochainsMap (L.pullAlong a s.w)
  let T := L.relativePull s
  let u := L.relativeDefect i z v hv
  let u' := T.f (n + 1) u
  have hu' : (M.relativeCochains i').d (n + 1) (n + 2) u' = 0 :=
    (ConcreteCategory.congr_hom (T.comm _ _) u).trans
      ((congrArg (T.f (n + 2)) (L.d_relativeDefect i z v hv)).trans (map_zero _))
  let e := L.extendNormalizedByZero i v
  let e' := M.extendNormalizedByZero i' (G.f n v)
  have he : (M.restrictNormalized i').f n (F.f n e) = G.f n v :=
    (ConcreteCategory.congr_hom (congrArg (fun k ↦ k.f n) (L.restrictNormalized_square s)) e).trans
      (congrArg (G.f n) (L.restrictNormalized_extendByZero i v))
  let w : (M.relativeCochains i').X n := ⟨F.f n e - e', by
    change (M.restrictNormalized i').f n (F.f n e - e') = 0
    rw [map_sub, sub_eq_zero]
    exact he.trans (M.restrictNormalized_extendByZero i' (G.f n v)).symm⟩
  refine (L.relativeClass_map i T u (L.d_relativeDefect i z v hv) u' hu' rfl).trans
    (M.relativeClass_eq_of_d i' _ _ _ _ w (Subtype.ext ?_))
  change M.normalizedCochains.d n (n + 1) (F.f n e - e') =
    F.f (n + 1) (L.normalizedCochains.d n (n + 1) e - z.val) -
      (M.normalizedCochains.d n (n + 1) e' - F.f (n + 1) z.val)
  rw [map_sub, map_sub, sub_sub_sub_cancel_right]
  exact congrArg (· - M.normalizedCochains.d n (n + 1) e')
    (ConcreteCategory.congr_hom (F.comm n (n + 1)) e)

/-- A refinement killing the obstruction admits an actual solution extending the
pulled-back boundary cochain. -/
theorem exists_restrictNormalized_primitive_of_pull_zero
    (h : L.relativeCohomologyPull s (n + 1) (L.relativePrimitiveObstruction i z v hv) = 0) :
    ∃ u : (L.pullback b).normalizedCochains.X n,
      (L.pullback b).normalizedCochains.d n (n + 1) u = (L.restrictNormalized b).f (n + 1) z.val ∧
      ((L.pullback b).restrictNormalized i').f n u =
        (normalizedCochainsMap (L.pullAlong a s.w)).f n v :=
  ((L.pullback b).relativePrimitiveObstruction_eq_zero_iff i' _ _
    (L.relativePrimitive_pull s z v hv)).mp
      ((L.relativePrimitiveObstruction_naturality s z v hv).symm.trans h)

end EtaleHomotopy.LocalSystem
