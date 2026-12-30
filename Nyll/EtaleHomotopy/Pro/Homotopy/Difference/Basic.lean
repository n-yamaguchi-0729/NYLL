/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Segment
public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Image

/-!
# Difference of two fillings at a prescribed boundary point

Form the difference cube at the cubical origin and transport its class
to the chosen boundary point. The path in the disk is immaterial.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Topology Topology.Homotopy

universe u

namespace EtaleHomotopy.Difference

open CellLift Higher.Collar Cell

variable {n : ℕ} [NeZero n] {Z : TopCat.{u}}

/-- The abelian coefficient fiber, retaining the group notation also
in dimension one. -/
abbrev Fiber (n : ℕ) (Z : Type u) [TopologicalSpace Z] (z : Z) :=
  Additive (HomotopyGroup (Fin n) Z z)

section

variable {X : Type u} [TopologicalSpace X] {x y z : X}

/-- Transport of classes, written additively. -/
def act (r : Path x y) : Fiber n X x →+ Fiber n X y :=
  MonoidHom.toAdditive (transportEquiv r (Fin n)).toMonoidHom

theorem act_refl (a : Fiber n X x) : act (Path.refl x) a = a :=
  congrArg Additive.ofMul (transport_refl x (Additive.toMul a))

theorem act_trans (r : Path x y) (s : Path y z) (a : Fiber n X x) :
    act (r.trans s) a = act s (act r a) :=
  congrArg Additive.ofMul (transport_trans r s (Additive.toMul a))

theorem act_homotopic {r s : Path x y} (h : r.Homotopic s) (a : Fiber n X x) :
    act r a = act s a :=
  congrArg Additive.ofMul (transport_homotopic h (Additive.toMul a))

end

/-- Pull a map of the simplex back to the cubical disk. -/
abbrev cube (g : ambient n ⟶ Z) : C(Box n, Z) := g.hom.comp (disk n).toContinuousMap

theorem cube_eq {g h : ambient n ⟶ Z} (e : inclusion n ≫ g = inclusion n ≫ h)
    (z : Box n) (hz : z ∈ Cube.boundary (Fin n)) : cube g z = cube h z := by
  obtain ⟨a, ha⟩ := (disk_mem.{u} z).mpr hz
  exact (congrArg g ha.symm).trans ((ConcreteCategory.congr_hom e a).trans (congrArg h ha))

/-- The difference based at the image of the cubical origin. -/
def atOrigin (g h : ambient n ⟶ Z) (e : inclusion n ≫ g = inclusion n ≫ h) :
    Fiber n Z (g (disk n 0)) :=
  cl (loop (cube g) (cube h) (cube_eq e))

/-- Difference of two fillings with a common boundary, in the fiber at
their specified common value. Both markings are included for symmetry. -/
def diff (a : shell n) (g h : ambient n ⟶ Z) (e : inclusion n ≫ g = inclusion n ≫ h)
    (z : Z) (hg : g (inclusion n a) = z) (_hh : h (inclusion n a) = z) : Fiber n Z z :=
  act (((radial (inclusion n a)).map g.hom.continuous).cast rfl hg.symm) (atOrigin g h e)

/-- With constant boundary values, the difference is subtraction of
the two represented classes, at every boundary point. -/
theorem diff_constant [Nontrivial (Fin n)] (a : shell n) (g h : ambient n ⟶ Z)
    (e : inclusion n ≫ g = inclusion n ≫ h) (z : Z)
    (hg : ∀ b, g (inclusion n b) = z) (hh : ∀ b, h (inclusion n b) = z) :
    diff a g h e z (hg a) (hh a) = cl (diskLoop z g.hom hg) - cl (diskLoop z h.hom hh) := by
  have hx : g (disk n 0) = z := (diskLoop z g.hom hg).property _ ⟨0, Or.inl rfl⟩
  subst z
  unfold diff
  rw [act_homotopic (radial_null a g hg), act_refl]
  exact loop_class (cube_eq e) (diskLoop _ g.hom hg).property (diskLoop _ h.hom hh).property

end EtaleHomotopy.Difference
