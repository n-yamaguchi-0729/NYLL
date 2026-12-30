/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.LayerFamily

/-!
# Rigidity of all levels and of matching schemes

For a connected source, two maps into a matching scheme that agree over the
base and at one geometric point agree everywhere. Consequently a degeneracy
with a specified boundary has a section on each component that it meets.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidDiagram

variable {P : PointFamily.{u}} {X S T : Scheme.{u}} {I : ℕ → Prop} [Downward I]
  [PreconnectedSpace S] [Nonempty T] {n : ℕ}

/-- Maps into a level of a rigid hypercover are determined by one point over the base. -/
theorem level_ext_of_point (U : RigidDiagram P X I) (n : ℕ) (hn : I n)
    {g h : S ⟶ U.obj n hn} (w : g ≫ U.π n hn = h ≫ U.π n hn)
    (t : T ⟶ S) (e : t ≫ g = t ≫ h) : g = h := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have := (U.cover n hn).etale
    have := (U.cover n hn).separated
    refine etale_hom_ext_of_point (q := U.comparison n hn) ?_ rfl t e
    refine EtaleDiagram.matching_ext ?_ fun {m} a hm => ?_
    · rw [Category.assoc, Category.assoc, U.comparison_π]
      exact w
    · rw [Category.assoc, Category.assoc, U.comparison_face]
      refine ih m hm (Downward.lt hm hn)
        (g := g ≫ U.map a (Downward.lt hm hn) hn) (h := h ≫ U.map a (Downward.lt hm hn) hn)
        ?_ ?_
      · rw [Category.assoc, Category.assoc, U.map_π]
        exact w
      · rw [← Category.assoc, ← Category.assoc, e]

variable (U : RigidDiagram P X (belowDegree n))

/-- The same separatedness test for the matching scheme. -/
theorem matching_ext_of_point {g h : S ⟶ U.matching} (w : g ≫ U.matchingπ = h ≫ U.matchingπ)
    (t : T ⟶ S) (e : t ≫ g = t ≫ h) : g = h := by
  refine EtaleDiagram.matching_ext w fun {m} a hm => ?_
  refine U.level_ext_of_point m hm ?_ t ?_
  · rw [Category.assoc, Category.assoc, U.face_π]
    exact w
  · rw [← Category.assoc, ← Category.assoc, e]

/-- Restricting a degenerate boundary along any section of its operator gives the
original simplex. -/
@[reassoc]
theorem induced_section {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) [IsSplitEpi a] (hm : m < n) :
    U.induced a hm ≫ U.face (section_ a) hm = 𝟙 _ := by
  rw [U.induced_face, IsSplitEpi.id, U.map_id]

/-- A degeneracy fills the entire component of the matching scheme through any
one of its geometric points. -/
theorem component_factors_induced [IsLocallyNoetherian X] {m : ℕ}
    (a : ⦋n⦌ ⟶ ⦋m⦌) [Epi a] (hm : m < n) {i : P.ι}
    (x : P.spec i ⟶ U.matching) (y : P.spec i ⟶ U.obj m hm) (hy : y ≫ U.induced a hm = x) :
    ∃ z : (componentOpen (x (P.pt i)) : Scheme.{u}) ⟶ U.obj m hm,
      z ≫ U.induced a hm = (componentOpen (x (P.pt i))).ι := by
  have := isSplitEpi_of_epi a
  let A := componentOpen (x (P.pt i))
  let z := A.ι ≫ U.face (section_ a) hm
  let s : P.spec i ⟶ (A : Scheme.{u}) := liftToComponent x _ ⟨P.pt i, rfl⟩
  have hs : s ≫ A.ι = x := liftToComponent_ι _ _ _
  refine ⟨z, U.matching_ext_of_point ?_ s ?_⟩
  · rw [Category.assoc, U.induced_π, show z = A.ι ≫ _ from rfl, Category.assoc, U.face_π]
  · rw [show z = A.ι ≫ _ from rfl, ← Category.assoc s, ← Category.assoc s,
      hs, ← hy, Category.assoc y, U.induced_section, Category.comp_id]

end RigidDiagram

end EtaleHomotopy
