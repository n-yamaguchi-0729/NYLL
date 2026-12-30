/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Solution

/-!
# Transport of normalized solutions

A cosimplicial cochain map carrying one obstruction cocycle to another
acts on the corresponding sets of solutions. This action respects
composition and commutes with the translation by local cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex AlgebraicTopology

universe u

namespace EtaleHomotopy.LocalSystem

private theorem fromOpcycles_naturality {C D : CochainComplex Ab.{u} ℕ}
    (g : C ⟶ D) (n : ℕ) :
    opcyclesMap g n ≫ D.fromOpcycles n (n + 1) =
      C.fromOpcycles n (n + 1) ≫ g.f (n + 1) := by
  apply (cancel_epi (C.pOpcycles n)).mp
  rw [p_opcyclesMap_assoc, D.p_fromOpcycles, C.p_fromOpcycles_assoc, g.comm]

variable {X Y Z : SSet.{u}} {L : LocalSystem X Ab.{u}} {M : LocalSystem Y Ab.{u}}
  {N : LocalSystem Z Ab.{u}} (a : L.cosimplicial ⟶ M.cosimplicial) {n : ℕ}
  {z : L.normalizedCocycles (n + 1)} {w : M.normalizedCocycles (n + 1)}
  {u : N.normalizedCocycles (n + 1)} (ha : normalizedCocycleMap a (n + 1) z = w)

/-- The induced map on primitive classes. -/
def normalizedSolutionMap : L.normalizedSolution z → M.normalizedSolution w :=
  fun x ↦ ⟨opcyclesMap (normalizedCochainsMap a) n x.val, by
    have t := fromOpcycles_naturality (normalizedCochainsMap a) n
    exact (ConcreteCategory.congr_hom t x.val).trans
      ((congrArg ((normalizedCochainsMap a).f (n + 1)) x.property).trans
        (congrArg Subtype.val ha))⟩

theorem normalizedSolutionMap_of (v : L.normalizedCochains.X n)
    (hv : L.normalizedCochains.d n (n + 1) v = z.val) :
    normalizedSolutionMap a ha (L.normalizedSolutionOf z v hv) =
      M.normalizedSolutionOf w ((normalizedCochainsMap a).f n v)
        ((ConcreteCategory.congr_hom ((normalizedCochainsMap a).comm n (n + 1)) v).trans
          ((congrArg ((normalizedCochainsMap a).f (n + 1)) hv).trans (congrArg Subtype.val ha))) :=
  Subtype.ext (ConcreteCategory.congr_hom (p_opcyclesMap (normalizedCochainsMap a) n) v)

theorem normalizedSolutionMap_id {a : L.cosimplicial ⟶ L.cosimplicial}
    (e : a = 𝟙 _) (ha : normalizedCocycleMap a (n + 1) z = z) (x : L.normalizedSolution z) :
    normalizedSolutionMap a ha x = x := by
  subst a
  exact Subtype.ext (ConcreteCategory.congr_hom (opcyclesMap_id L.normalizedCochains n) x.val)

theorem normalizedSolutionMap_comp (b : M.cosimplicial ⟶ N.cosimplicial)
    {c : L.cosimplicial ⟶ N.cosimplicial} (hb : normalizedCocycleMap b (n + 1) w = u)
    (hc : normalizedCocycleMap c (n + 1) z = u) (e : a ≫ b = c)
    (x : L.normalizedSolution z) :
    normalizedSolutionMap c hc x = normalizedSolutionMap b hb (normalizedSolutionMap a ha x) := by
  subst c
  exact Subtype.ext (ConcreteCategory.congr_hom
    (opcyclesMap_comp (normalizedCochainsMap a) (normalizedCochainsMap b) n) x.val)

theorem solutionInclusion_naturality (n : ℕ) :
    L.solutionInclusion n ≫ opcyclesMap (normalizedCochainsMap a) n =
      homologyMap ((alternatingCofaceMapComplex _).map a) n ≫ M.solutionInclusion n := by
  have t : (L.normalizedCohomologyIso n).inv ≫ homologyMap (normalizedCochainsMap a) n =
      homologyMap ((alternatingCofaceMapComplex _).map a) n ≫ (M.normalizedCohomologyIso n).inv :=
    (Iso.eq_comp_inv _).mpr (by
      erw [Category.assoc, normalizedCohomologyIso_naturality, Iso.inv_hom_id_assoc])
  unfold solutionInclusion
  erw [Category.assoc, ← homologyι_naturality, ← Category.assoc, t, Category.assoc]

theorem solutionShift_naturality (v : L.cohomology n) (x : L.normalizedSolution z) :
    normalizedSolutionMap a ha (L.solutionShift z v x) =
      M.solutionShift w (homologyMap ((alternatingCofaceMapComplex _).map a) n v)
        (normalizedSolutionMap a ha x) :=
  Subtype.ext ((map_add (opcyclesMap (normalizedCochainsMap a) n).hom _ _).trans
    (congrArg (· + opcyclesMap (normalizedCochainsMap a) n x.val)
      (ConcreteCategory.congr_hom (solutionInclusion_naturality a n) v)))

end EtaleHomotopy.LocalSystem
