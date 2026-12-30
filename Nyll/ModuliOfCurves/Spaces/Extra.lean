/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Spaces.Labels
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The fiber of retaining the first n labels

For a test object with an n-tuple of disjoint sections the remaining
coordinate can be any section that avoids those n graphs. Avoidance is
tested after arbitrary further base change, including nonreduced schemes.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Spaces.Family

open CategoryTheory AlgebraicGeometry Opposite

universe u v w

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {D : Type w} [Category.{v} D] {r : D ⥤ BigFppfOver B S hS}
  (F : Family r) {d e : D} {ι : Type}

/-- The section at a single index. -/
def coordinate (m : (F.configurations ι).Section d) (i : ι) : F.Section d :=
  ⟨m.val.val.coord i, (m.val.val.over i).trans m.property⟩

theorem coordinate_pull (g : d ⟶ e) (m : (F.configurations ι).Section e) (i : ι) :
    F.coordinate ((F.configurations ι).pull g m) i = F.pull g (F.coordinate m i) := by
  apply (F.sectionEquiv g).injective
  apply Subtype.ext
  change (F.total.map g).app _ (F.coordinate ((F.configurations ι).pull g m) i).val =
    (F.total.map g).app _ (F.pull g (F.coordinate m i)).val
  rw [pull_apply]
  exact congrArg (fun x => x.val.coord i) ((F.configurations ι).pull_apply g m)

variable {n : ℕ} (m : (F.configurations (Fin n)).Section d)

/-- A section of the complement of the old markings. -/
def Avoids (z : F.Section d) : Prop :=
  ∀ (i : Fin n) (W : BigFppfOver B S hS) (g : W ⟶ r.obj d),
    (F.total.obj d).map g.op (F.coordinate m i).val =
      (F.total.obj d).map g.op z.val → IsEmpty W.left.obj

/-- All choices of the extra label with the first n entries fixed. -/
abbrev Extensions :=
  {a : (F.configurations (Fin (n + 1))).Section d //
    F.retainSection Fin.castSuccEmb a = m}

theorem last_avoids (a : F.Extensions m) :
    F.Avoids m (F.coordinate a.val (Fin.last n)) := by
  obtain ⟨s, rfl⟩ := a
  intro i
  exact F.disjoint (Fin (n + 1)) s (Fin.castSucc_ne_last i)

variable (z : F.Section d)

/-- Append a section to the tuple, before imposing the disjointness condition. -/
def appendTuple : Tuple (F.proj.app d) (Fin (n + 1)) (op (r.obj d)) where
  base := m.val.val.base
  coord := Fin.snoc m.val.val.coord z.val
  over := by
    intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact z.property.trans m.property.symm
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact m.val.val.over i

theorem append_mem (hz : F.Avoids m z) :
    F.appendTuple m z ∈ (configuration (F.proj.app d) (Fin (n + 1))).obj (op (r.obj d)) := by
  apply (mem_configuration _ _).mpr
  intro i j hij W g he
  let v : Fin (n + 1) → (F.total.obj d).obj (op (r.obj d)) := Fin.snoc m.val.val.coord z.val
  change (F.total.obj d).map g (v i) = (F.total.obj d).map g (v j) at he
  unfold v at he
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact (hij rfl).elim
    | cast j =>
      rw [Fin.snoc_last, Fin.snoc_castSucc] at he
      exact hz j W.unop g.unop he.symm
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_castSucc] at he
      exact hz i W.unop g.unop he
    | cast j =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at he
      exact F.disjoint (Fin n) m (fun h => hij (congrArg Fin.castSucc h)) W.unop g.unop he

/-- Append the avoiding section and record the exact equality on the retained entries. -/
def extend (hz : F.Avoids m z) : F.Extensions m :=
  ⟨⟨⟨F.appendTuple m z, F.append_mem m z hz⟩, m.property⟩, by
    refine Subtype.ext (Subtype.ext (Tuple.ext rfl ?_))
    exact Fin.snoc_comp_castSucc⟩

/-- The last coordinate identifies the fiber with sections avoiding the given markings. -/
def extraEquiv : F.Extensions m ≃ {z : F.Section d // F.Avoids m z} where
  toFun a := ⟨F.coordinate a.val (Fin.last n), F.last_avoids m a⟩
  invFun s := F.extend m s.val s.property
  left_inv a := by
    obtain ⟨s, rfl⟩ := a
    refine Subtype.ext (Subtype.ext (Subtype.ext (Tuple.ext rfl ?_)))
    exact Fin.snoc_init_self s.val.val.coord
  right_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    exact Fin.snoc_last (α := fun _ : Fin (n + 1) => (F.total.obj d).obj (op (r.obj d)))
      s.val.val m.val.val.coord

end Nyll.ModuliOfCurves.Spaces.Family
