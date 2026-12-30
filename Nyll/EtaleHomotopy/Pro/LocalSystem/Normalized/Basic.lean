/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cohomology
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# Normalized local cochains

A cochain is a family of values, one in the fiber of each simplex.
The normalized subgroup consists of those families which vanish on
degenerate simplices. This agrees with the intersection of the kernels
of all codegeneracies, including the transports of coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} (L : LocalSystem X Ab.{u}) {n : ℕ}

theorem cochain_ext {v w : L.cochains.X n}
    (h : ∀ x : X _⦋n⦌, L.eval x v = L.eval x w) : v = w :=
  Concrete.limit_ext (Discrete.functor fun x : X _⦋n⦌ ↦ L.fiber x) v w fun x ↦ h x.as

/-- Assemble the values at all simplices to obtain a local cochain. -/
def cochainOfValues (v : ∀ x : X _⦋n⦌, L.fiber x) : L.cochains.X n :=
  AddCommGrpCat.uliftZMultiplesAddEquiv (L.sections ⦋n⦌)
    (Pi.lift fun x ↦ (AddCommGrpCat.uliftZMultiplesAddEquiv (L.fiber x)).symm (v x))

theorem eval_cochainOfValues (v : ∀ x : X _⦋n⦌, L.fiber x) (x : X _⦋n⦌) :
    L.eval x (L.cochainOfValues v) = v x := by
  let a (y : X _⦋n⦌) := (AddCommGrpCat.uliftZMultiplesAddEquiv (L.fiber y)).symm (v y)
  exact (congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv (L.fiber x))
    (Pi.lift_comp_π a x)).trans ((AddCommGrpCat.uliftZMultiplesAddEquiv _).apply_symm_apply _)

/-- The subgroup of cochains zero on every degenerate simplex. -/
def normalizedGroup (n : ℕ) : AddSubgroup (L.cochains.X n) where
  carrier := {v | ∀ x ∈ X.degenerate n, L.eval x v = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hv hw x hx := (map_add _ _ _).trans (by rw [hv x hx, hw x hx, zero_add])
  neg_mem' hv x hx := (map_neg _ _).trans (by rw [hv x hx, neg_zero])

theorem normalizedGroup_zero : L.normalizedGroup 0 = ⊤ := by
  apply top_unique
  intro v _ x hx
  rw [SSet.degenerate_zero] at hx
  exact False.elim hx

/-- In positive degrees, vanishing on the degenerate simplices can
equivalently be tested by the codegeneracy operators. -/
theorem mem_normalizedGroup_succ (v : L.cochains.X (n + 1)) :
    v ∈ L.normalizedGroup (n + 1) ↔
      ∀ i : Fin (n + 1), L.sectionsMap (SimplexCategory.σ i) v = 0 := by
  constructor
  · intro h i
    refine L.cochain_ext (n := n) fun x ↦ ?_
    have t := ConcreteCategory.congr_hom
      (L.sectionsMap_eval (SimplexCategory.σ i) (y := x) rfl) v
    exact t.trans ((congrArg (L.transport (SimplexCategory.σ i) (y := x) rfl)
      (h _ (X.σ_mem_degenerate i x))).trans ((map_zero _).trans (map_zero _).symm))
  · intro h x hx
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx
    obtain ⟨i, y, rfl⟩ := hx
    let t := L.transport (SimplexCategory.σ i) (y := y) rfl
    apply (AddCommGrpCat.mono_iff_injective t).mp inferInstance
    have e := ConcreteCategory.congr_hom
      (L.sectionsMap_eval (SimplexCategory.σ i) (y := y) rfl) v
    exact e.symm.trans ((congrArg (L.eval y) (h i)).trans
      ((map_zero _).trans (map_zero t.hom).symm))

/-- A normalized cochain is determined by completely arbitrary values
on the nondegenerate simplices. -/
def normalizedGroupEquiv (n : ℕ) :
    L.normalizedGroup n ≃+ (∀ x : X.nonDegenerate n, L.fiber x.val) := by
  classical
  let extend (w : ∀ x : X.nonDegenerate n, L.fiber x.val) (x : X _⦋n⦌) : L.fiber x :=
    if h : x ∈ X.nonDegenerate n then w ⟨x, h⟩ else 0
  refine
    { toFun := fun v x ↦ L.eval x.val v.val
      invFun := fun w ↦ ⟨L.cochainOfValues (extend w), ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun v w ↦ funext fun x ↦ map_add (L.eval x.val).hom v.val w.val }
  · intro x hx
    rw [eval_cochainOfValues]
    exact dite_eq_right ((X.mem_degenerate_iff_notMem_nonDegenerate x).mp hx)
  · intro v
    refine Subtype.ext (L.cochain_ext fun x ↦ ?_)
    rw [eval_cochainOfValues]
    unfold extend
    split
    · rfl
    · exact (v.property x ((X.mem_degenerate_iff_notMem_nonDegenerate x).mpr ‹_›)).symm
  · intro w
    funext x
    exact (L.eval_cochainOfValues (extend w) x.val).trans (dite_eq_left x.property)

variable {L} {M : LocalSystem Y Ab.{u}}

/-- A map of cosimplicial cochains preserves the normalized subgroup.
This applies to both pullback and change of coefficients. -/
theorem map_mem_normalizedGroup (a : L.cosimplicial ⟶ M.cosimplicial)
    {v : L.cochains.X n} (h : v ∈ L.normalizedGroup n) :
    a.app ⦋n⦌ v ∈ M.normalizedGroup n := by
  cases n with
  | zero => rw [normalizedGroup_zero]; exact AddSubgroup.mem_top _
  | succ n =>
    refine (M.mem_normalizedGroup_succ _).mpr fun i ↦ ?_
    exact (ConcreteCategory.congr_hom (a.naturality (SimplexCategory.σ i)) v).symm.trans
      ((congrArg (a.app ⦋n⦌) ((L.mem_normalizedGroup_succ v).mp h i)).trans (map_zero _))

end EtaleHomotopy.LocalSystem
