/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.DualNumberCriterion
public import Nyll.ModuliOfCurves.Stacks.SchemePoint
public import StacksFrontier.Algebra.TrivSqZeroExtKernel
public import StacksFrontier.AlgebraicGeometry.Smooth.FormallySmoothScheme
public import StacksFrontier.AlgebraicGeometry.Spaces.CoveringAlgebraic
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteType
public import StacksFrontier.AlgebraicGeometry.Spaces.FormallyUnramifiedEtaleCharts
public import StacksFrontier.AlgebraicGeometry.Spaces.Unramified

/-!
# Geometric infinitesimal points of an algebraic space

Check injectivity of reduction on dual number points on the space
itself. Étale charts are formally unramified, so the test passes to
the charts. No representability of the space by a scheme is needed.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {B : BigFppfSite.{u}}
  (hk : B.Contains (Spec (.of k))) (hD : B.Contains (Spec (.of (DualNumber k))))

/-- The dual numbers in the big site of the field. -/
abbrev thick : BigFppfOver B (Spec (.of k)) hk :=
  Family.onSite (Over.mk (dualNumberToBase k)) hk hD

/-- The reduction of the dual numbers in that site. -/
abbrev reduction : Over.mk (𝟙 (B.obj hk)) ⟶ thick hk hD :=
  Over.homMk
    (show B.obj hk ⟶ B.obj hD from
      ⟨Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)⟩) (by
        apply B.inclusion.map_injective
        change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫
          dualNumberToBase k = 𝟙 _
        rw [dualNumberToBase, ← Spec.map_comp, ← Spec.map_id]
        congr 1)

theorem squareZero_reduction :
    Space.IsSquareZeroClosedImmersion B (Spec (.of k)) hk (reduction hk hD) := by
  apply Stacks.Smooth.isFirstOrderThickening_specMap
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
  · exact fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
  · rw [pow_two]
    exact TrivSqZeroExt.ker_fstHom_mul_self_eq_bot (R := k) (M := k)

variable (X : (BigFppfOver B (Spec (.of k)) hk)ᵒᵖ ⥤ Type u)

private theorem injective_on_chart
    (hX : Function.Injective (X.map (reduction hk hD).op))
    (U : BigFppfOver B (Spec (.of k)) hk) (a : yoneda.obj U ⟶ X)
    (ha : Space.FormallyUnramified a) :
    Function.Injective ((yoneda.obj U).map (reduction hk hD).op) := by
  intro f g hfg
  have he : a.app _ f = a.app _ g := hX (by
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hfg])
  exact ha _ _ (inferInstanceAs (IsAffine (Spec (.of k))))
    (inferInstanceAs (IsAffine (Spec (.of (DualNumber k))))) (reduction hk hD)
    (squareZero_reduction hk hD) _ _ (a.naturality_apply _ f) f g ⟨rfl, rfl⟩ ⟨hfg.symm, he.symm⟩

/-- Injectivity of reduction on `k[ε]`-points suffices to prove unramifiedness
of the structure map of a locally finite type algebraic space over an
algebraically closed field. -/
theorem unramified [IsAlgClosed k]
    (hlft : Space.IsLocallyOfFiniteType B (Spec (.of k)) hk (terminal.from X))
    (hX : Function.Injective (X.map (reduction hk hD).op)) :
    Space.IsUnramified B (Spec (.of k)) hk (terminal.from X) := by
  intro U V a b f ha _ _
  let e := (Space.isTerminal_yoneda_obj_base B (Spec (.of k)) hk).uniqueUpToIso terminalIsTerminal
  have : LocallyOfFiniteType (B.inclusion.map U.hom) :=
    hlft U _ a e.hom (Family.toIdentity U) ha (Space.presheaf_etale_of_iso B _ hk e)
      (terminalIsTerminal.hom_ext _ _)
  have hu : Unramified (B.inclusion.map U.hom) := by
    refine unramified_of_dualNumber_ext _ fun v w hv hw h => ?_
    let v' : thick hk hD ⟶ U := Over.homMk
      (show B.obj hD ⟶ U.left from ⟨v⟩) (B.inclusion.map_injective hv)
    let w' : thick hk hD ⟶ U := Over.homMk
      (show B.obj hD ⟶ U.left from ⟨w⟩) (B.inclusion.map_injective hw)
    have h' : reduction hk hD ≫ v' = reduction hk hD ≫ w' :=
      Over.OverMorphism.ext (B.inclusion.map_injective h)
    have hvw : v' = w' := injective_on_chart hk hD X hX U a
      (Space.formallyUnramified_of_etale B _ hk a ha) h'
    exact congrArg (BigFppfOver.toScheme B (Spec (.of k)) hk).map hvw
  have hc : Unramified (B.inclusion.map f.left ≫ B.inclusion.map V.hom) := by
    rw [← B.inclusion.map_comp, Over.w f]
    exact hu
  exact unramified_of_comp (B.inclusion.map f.left) (B.inclusion.map V.hom)

end Nyll.ModuliOfCurves.Infinitesimal
