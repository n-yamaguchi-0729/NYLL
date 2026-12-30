/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Atlas
public import Nyll.ModuliOfCurves.Covers.GaloisCategory
public import StacksFrontier.AlgebraicGeometry.Spaces.CoveringSieveDescent

/-!
# Connectedness from a presentation

A compatible clopen on the base is determined by its restriction to a
family of tests meeting every point. In the fppf topology that condition
follows from the local lifting property of an atlas. In particular a
surjective étale atlas with connected source suffices.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w v' w'

namespace Cover

variable {D : Type w} [Category.{v} D] {E : Type w'} [Category.{v'} E]
  {r : D ⥤ Scheme.{u}} (j : E ⥤ D)

/-- Connectedness descends from tests meeting every point of every scheme. -/
theorem testConnected_of_surjective (hc : TestConnected (j ⋙ r))
    (h : ∀ (d : D) (x : r.obj d), ∃ (a : E) (g : j.obj a ⟶ d), x ∈ Set.range (r.map g)) :
    TestConnected r where
  point := by
    obtain ⟨a, ha⟩ := hc.point
    exact ⟨j.obj a, ha⟩
  clopen U hU ht := by
    have hd : (∀ a, U (j.obj a) = ∅) ∨ (∀ a, U (j.obj a) = Set.univ) :=
      hc.clopen (fun a => U (j.obj a)) (fun a => hU (j.obj a))
        (fun {_ _} f => ht (j.map f))
    rcases hd with he | hf
    · left
      intro d
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨a, g, y, rfl⟩ := h d x
      have hy : y ∈ (r.map g) ⁻¹' U d := hx
      rw [ht g, he a] at hy
      exact hy
    · right
      intro d
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨a, g, y, rfl⟩ := h d x
      change y ∈ (r.map g) ⁻¹' U d
      rw [ht g, hf a]
      exact Set.mem_univ _

end Cover

namespace StackCovers

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {W Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS)} (j : W ⟶ Y)

theorem surjective_of_localCharts (h : HasLocalCharts j) (d : Y.val.obj) (x : (base Y).obj d) :
    ∃ (a : W.val.obj) (g : j.hom.toFunctor.obj a ⟶ d), x ∈ Set.range ((base Y).map g) := by
  obtain ⟨R, hR, hl⟩ := h (Y.val.p.obj d) ⟨d, rfl⟩
  obtain ⟨V, k, hk, _, _, hx⟩ := BigFppfOver.exists_mem_of_mem_topology B S hS hR x
  obtain ⟨a, g, hg⟩ := hl hk
  have he := IsHomLift.domain_eq Y.val.p k g
  subst V
  have he' : k = Y.val.p.map g := IsHomLift.eq_of_isHomLift Y.val.p k g
  subst k
  exact ⟨a, g, hx⟩

theorem testConnected_of_localCharts (h : HasLocalCharts j) (hc : Cover.TestConnected (base W)) :
    Cover.TestConnected (base Y) := by
  refine Cover.testConnected_of_surjective j.hom.toFunctor ?_ (surjective_of_localCharts j h)
  rw [base_eq j]
  exact hc

variable (U : BigFppfOver B S hS)

theorem testConnected_scheme [ConnectedSpace U.left.obj] :
    Cover.TestConnected (base (Stack.schemeFibredCategory B S hS U)) := by
  let a := Over.mk (𝟙 U)
  let : ConnectedSpace ((base (Stack.schemeFibredCategory B S hS U)).obj a) :=
    inferInstanceAs (ConnectedSpace U.left.obj)
  exact Cover.testConnected_of_chart (r := base (Stack.schemeFibredCategory B S hS U)) a
    (fun d => ⟨Over.mkIdTerminal.from d⟩)

/-- An étale atlas with connected source gives the clopen criterion on the stack. -/
theorem testConnected_of_etale_atlas [ConnectedSpace U.left.obj]
    (a : Stack.schemeFibredCategory B S hS U ⟶ Y)
    (ha : Stack.IsRelativelyEtale B S hS a)
    (hs : Stack.HasRelativeProperty.{u, u, u + 1, u + 1} B S hS
      (Space.surjectiveMorphismProperty B S hS) a ha.1) :
    Cover.TestConnected (base Y) :=
  testConnected_of_localCharts a (localCharts_of_etale a ha hs) (testConnected_scheme U)

end StackCovers

end Nyll.ModuliOfCurves
