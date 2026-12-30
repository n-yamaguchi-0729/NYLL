/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.ClosedElement
public import Nyll.EtaleCohomology.Families.ResidueTransport

/-!
# Frobenius comparison at every closed point of the base

At a closed point, the element used in the weight theorem for curves is
conjugate on rational fibre cohomology to the pullback by the geometric
Frobenius of that fibre. The statement applies to any Cartesian model of
the fibre over the residue field.
-/

public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.EtaleCohomology Stacks.Frobenius EtaleCohomology.Classical

namespace EtaleCohomology.Families

variable {Ω k : Type u} [Field Ω] [IsSepClosed Ω] [Field k] [Finite k]
    (B : BigEtaleSite.{u}) (Y : B.Scheme) [ConnectedSpace Y.obj]
    (a : Y.obj ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    {X T : Scheme.{u}} (g : X ⟶ Y.obj) [IsProper g] [Smooth g]
    (hΩ : B.Contains (Spec (.of Ω))) (b : Spec (.of Ω) ⟶ Y.obj)
    (y : GeometricPoint (Spec (.of Ω))) (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X)
    (sq : IsPullback e h g b)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Γ(X, ⊤))) (i : ℕ)
    (c : closedPoints Y.obj) [Fintype (Y.obj.residueField c.val)]
    (hc : B.Contains (Spec (.of (Y.obj.residueField c.val))))
    {X' : Scheme.{u}} (d : X' ⟶ Spec (.of (Y.obj.residueField c.val)))
    [IsProper d] [Smooth d] (π : X' ⟶ X)
    (s : IsPullback π d g (Y.obj.fromSpecResidueField c.val)) (hℓ' : IsUnit (ℓ : Γ(X', ⊤)))

include hc s hℓ' in
/-- The rational comparison intertwining the closed-point element of
the fundamental group and geometric Frobenius pullback. -/
theorem closedFrobenius_transport (p q : ℕ) [Fact p.Prime]
    [CharP (Y.obj.residueField c.val) p]
    (hcard : Fintype.card (Y.obj.residueField c.val) = p ^ q) :
    let K := AlgebraicClosure (Y.obj.residueField c.val)
    ∃ L : rationalEllAdicCohomology ℓ T i ≃ₗ[ℚ_[ℓ]]
        rationalEllAdicCohomology ℓ (fieldBaseChange (Over.mk d) K) i,
      ∀ v, L (rationalMonodromy B Y hΩ b y g h e sq hℓ i
          (geometricFrobeniusFamily a (y.map b) c) v) =
        rationalEllAdicCohomologyPullback ℓ
          (geometricFrobeniusBaseChange (Over.mk d) K p q hcard) i (L v) := by
  intro K
  let f : (⟨_, hc⟩ : B.Scheme) ⟶ Y := ObjectProperty.homMk (Y.obj.fromSpecResidueField c.val)
  have : IsProper (Over.mk d).hom := inferInstanceAs (IsProper d)
  have : Smooth (Over.mk d).hom := inferInstanceAs (Smooth d)
  rw [geometricFrobeniusFamily_eq a (y.map b) c]
  exact rationalMonodromy_frobenius K B hc f g (Over.mk d) π s hΩ b y h e sq
    (closedPointPath (y.map b) c) hℓ hℓ' i p q hcard

end EtaleCohomology.Families
