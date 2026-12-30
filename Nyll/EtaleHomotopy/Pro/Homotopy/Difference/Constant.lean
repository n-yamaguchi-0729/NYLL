/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Loop

/-!
# Difference cubes for constant boundary conditions

If both fillings take one value on the whole boundary, folding does
not change their homotopy classes. The difference cube then has the
class of the first filling minus the class of the second.
-/

@[expose] public section

noncomputable section

open ContinuousMap
open scoped Topology Topology.Homotopy unitInterval

namespace EtaleHomotopy.Difference

open CellLift Higher.Collar

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] {x : X}

/-- A based cube precomposed with the folding of the side faces. -/
def folded (p : Ω^ (Fin n) X x) : Ω^ (Fin n) X x :=
  ⟨p.val.comp (folding n).fold, fun _ hx ↦ p.property _ (fold_boundary hx)⟩

theorem folded_homotopic (p : Ω^ (Fin n) X x) :
    GenLoop.Homotopic p (folded p) := by
  let F := folding n
  exact ⟨{
    toFun := fun w ↦ p (F.H w)
    continuous_toFun := p.val.continuous.comp F.H.continuous
    map_zero_left := fun z ↦ congrArg p.val (F.H.apply_zero z)
    map_one_left := fun z ↦ congrArg p.val (F.H.apply_one z)
    prop' := fun t z hz ↦ (p.property _ (F.mem t z hz)).trans (p.property z hz).symm }⟩

private theorem second_eq (z : Box n) (a : I) :
    (fun j ↦ if j = 0 then σ (Function.update z 0 a 0) else Function.update z 0 a j) =
      Function.update z 0 (σ a) := by
  funext i
  rw [Function.update_self]
  by_cases e : i = 0
  · subst i
    rw [ite_eq_left rfl, Function.update_self]
  · rw [ite_eq_right e, Function.update_of_ne e, Function.update_of_ne e]

private theorem loop_eq {g h : C(Box n, X)}
    (e : ∀ z, z ∈ Cube.boundary (Fin n) → g z = h z)
    (hg : ∀ z, z ∈ Cube.boundary (Fin n) → g z = g 0)
    (hh : ∀ z, z ∈ Cube.boundary (Fin n) → h z = g 0) :
    loop g h e = GenLoop.transAt 0 (folded ⟨g, hg⟩) (GenLoop.symmAt 0 (folded ⟨h, hh⟩)) := by
  apply GenLoop.ext
  intro z
  change pair g h z = GenLoop.transAt 0 _ _ z
  simp only [pair, GenLoop.transAt, GenLoop.symmAt, GenLoop.coe_copy]
  split
  · rfl
  · rw [second_eq]
    rfl

/-- The class of a based cube, in additive notation. -/
def cl (p : Ω^ (Fin n) X x) : Additive (HomotopyGroup (Fin n) X x) :=
  Additive.ofMul (Quotient.mk'' p)

theorem folded_class (p : Ω^ (Fin n) X x) : cl (folded p) = cl p :=
  congrArg Additive.ofMul (Quotient.sound (GenLoop.Homotopic.symm (folded_homotopic p)))

private theorem transAt_class (p q : Ω^ (Fin n) X x) :
    cl (GenLoop.transAt 0 p (GenLoop.symmAt 0 q)) = -cl q + cl p := by
  apply Additive.toMul.injective
  let mk : Ω^ (Fin n) X x → HomotopyGroup (Fin n) X x := Quotient.mk''
  change mk _ = (mk q)⁻¹ * mk p
  refine Eq.trans ?_ (congrArg (· * mk p)
    (HomotopyGroup.inv_spec (i := 0) (p := q)).symm)
  exact (HomotopyGroup.mul_spec (i := 0) (p := GenLoop.symmAt 0 q) (q := p)).symm

/-- Calculation of the difference cube for two based cubes. -/
theorem loop_class [Nontrivial (Fin n)] {g h : C(Box n, X)}
    (e : ∀ z, z ∈ Cube.boundary (Fin n) → g z = h z)
    (hg : ∀ z, z ∈ Cube.boundary (Fin n) → g z = g 0)
    (hh : ∀ z, z ∈ Cube.boundary (Fin n) → h z = g 0) :
    cl (loop g h e) = cl ⟨g, hg⟩ - cl ⟨h, hh⟩ := by
  rw [loop_eq e hg hh, transAt_class, folded_class, folded_class, add_comm, sub_eq_add_neg]

end EtaleHomotopy.Difference
