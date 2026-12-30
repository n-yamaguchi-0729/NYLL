/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.Stabilizer
public import Nyll.ModuliOfCurves.Stacks.FieldModel
public import Nyll.ModuliOfCurves.Stacks.UnderlyingCurve
public import StacksFrontier.AlgebraicGeometry.Stacks.IsomGroupSpace

/-!
# The kernel of reduction on the stabilizer in the moduli of curves

Starting with the actual isomorphism space on the slice of the big site,
a nonidentity infinitesimal automorphism gives a nonzero vector field
on a smooth proper integral curve of the prescribed genus with a zero
at each of the distinct labels.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack Stacks.Curves Infinitesimal

universe u

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase) (g n : ℕ)
  {k : Type u} [Field k] [IsAlgClosed k] (hk : B.Contains (Spec (.of k)))
  (hD : B.Contains (Spec (dual (.of k))))

theorem Mgn_exists_derivation_of_noninjective
    (x : (Mgn B hZ g n).val.p.Fiber (integerSiteObject B hZ hk))
    (hne : ¬ Function.Injective ((isomSpace B integerBase hZ (Mgn B hZ g n)
      (integerSiteObject B hZ hk) x x).map (reduction hk hD).op)) :
    ∃ (X : Scheme.{u}) (p : X ⟶ Spec (.of k)), IsProper p ∧ Smooth p ∧
      IsCurve k p ∧ genus p = g ∧ ∃ D : SheafDerivationOf p, D ≠ 0 ∧
      ∃ s : Fin n → X, Function.Injective s ∧ ∀ i, ∃ h : IsClosed ({s i} : Set X),
        D.Fixes (s i) h := by
  let a := genusInclusion B hZ g
  let F := Curves.family a
  let y : Markings.El (F.markings (Fin n)) := x.val
  have he : Markings.forget (F.markings (Fin n)) ⋙
      (Curves.underlying a ⋙ curvesProjectionOver B hZ) = (Mgn B hZ g n).val.p :=
    congrArg (Markings.forget (F.markings (Fin n)) ⋙ ·) (Curves.underlying_over a)
  let C := (Curves.underlying a).obj y.base
  have hx : C.base = integerSiteObject B hZ hk := (CategoryTheory.Functor.congr_obj he y).trans
    x.property
  obtain ⟨X, p, hX, α, hα, hp, hs, hc, hg⟩ :=
    exists_field_model hk C (smooth_of_unpointed B hZ g y.base) hx
  let P : Markings.El (F.markings (Fin n)) ⥤ BigFppfOver B integerBase hZ := (Mgn B hZ g n).val.p
  have : P.IsFibered := (Mgn B hZ g n).property.isFibered
  exact ⟨X, p, hp, hs, hc, hg, F.exists_zeros_of_noninjective (P := P) p hX hk hD he x hx α hα
    (fun f => marked_eq_id_of_total_eq_id B hZ g f) hne⟩

end Nyll.ModuliOfCurves
