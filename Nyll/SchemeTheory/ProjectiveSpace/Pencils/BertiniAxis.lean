/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniPullbackFamily
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmoothIrreducibleMember
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SmoothEquidimensionalOverField

/-!
# Choosing a pencil axis in a prescribed linear system

Apply Bertini on the first member to the restriction of the ambient
linear system. Thus the new section actually lifts to the ambient
space. In the curve case a nonzero restriction is enough, since only
dimension zero of the axis will be needed.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Bertini

namespace AlgebraicGeometry

variable (D : FamilyDivisors.{u, u}) [IsAlgClosed D.k]
    (hgen : D.Generates) (himm : ∀ (n : ℕ) (b : Module.Basis (Fin (n + 1)) D.k D.V),
      D.IsImmersive b (D.generatesBy_basis hgen b))
    {Y : Scheme.{u}} [IsIntegral Y] (j : Y ⟶ D.X) [IsClosedImmersion j]
    [IsProper (j ≫ D.toBase)] (m : ℕ) [SmoothOfRelativeDimension (m + 1) (j ≫ D.toBase)]

include hgen himm

private theorem exists_axis_vector :
    ∃ v : D.V, (D.pullbackAlong j).sectionOf v ≠ 0 ∧
      (0 < m → Smooth (((D.pullbackAlong j).divisor v).subschemeι ≫ j ≫ D.toBase) ∧
        IrreducibleSpace ((D.pullbackAlong j).divisor v).subscheme) := by
  let E := D.pullbackAlong j
  have hg := FamilyDivisors.generates_pullbackAlong j hgen
  by_cases hm : 0 < m
  · have hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim E.X := by
      change (2 : WithBot ℕ∞) ≤ topologicalKrullDim Y
      rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (m + 1) (j ≫ D.toBase)]
      exact_mod_cast (show 2 ≤ m + 1 by omega)
    have : IsAlgClosed E.k := inferInstanceAs (IsAlgClosed D.k)
    have : IrreducibleSpace E.X := inferInstanceAs (IrreducibleSpace Y)
    have : IsProper E.toBase := inferInstanceAs (IsProper (j ≫ D.toBase))
    have : Smooth E.toBase := SmoothOfRelativeDimension.smooth (m + 1) (j ≫ D.toBase)
    obtain ⟨v, hv, hs, hi⟩ := E.exists_smooth_irreducibleSpace_divisor hg
      (fun n b => FamilyDivisors.isImmersive_pullbackAlong j (himm n b)) hdim
    exact ⟨v, hv, fun _ => ⟨hs, hi⟩⟩
  · obtain ⟨v, hv⟩ := E.exists_sectionOf_ne_zero hg (Classical.arbitrary Y)
    exact ⟨v, hv, fun h => (hm h).elim⟩

omit hgen himm [IsAlgClosed D.k] [IsClosedImmersion j] in
private theorem axis_dimension (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (h : s ≠ 0)
    (hs : 0 < m → Smooth ((zeroScheme Y L s).subschemeι ≫ j ≫ D.toBase) ∧
      IrreducibleSpace (zeroScheme Y L s).subscheme) :
    let J := zeroScheme Y L s
    (Nonempty J.subscheme → topologicalKrullDim J.subscheme = (m : WithBot ℕ∞)) ∧
      (0 < m → IsIntegral J.subscheme ∧
        SmoothOfRelativeDimension m (J.subschemeι ≫ j ≫ D.toBase)) := by
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (m + 1) (j ≫ D.toBase)
  have he [Nonempty (zeroScheme Y L s).subscheme] :
      topologicalKrullDim (zeroScheme Y L s).subscheme = (m : WithBot ℕ∞) :=
    Stacks.Chow.topologicalKrullDim_zeroScheme_eq_of_ne_zero
      (show Y ⟶ (Stacks.Chow.fieldChowSituation D.k).S from j ≫ D.toBase) L s h hd
  refine ⟨fun _ => he, fun hm => ?_⟩
  obtain ⟨hsm, hi⟩ := hs hm
  exact ⟨isIntegral_of_smooth_of_preconnectedSpace ((zeroScheme Y L s).subschemeι ≫ j ≫ D.toBase),
    smoothOfRelativeDimension_of_equidimensional D.k _ (.of_preirreducibleSpace _) m he⟩

/-- The second section comes from the same linear system, has nonzero
restriction, and defines a smooth integral axis when the axis has
positive dimension. Every nonempty axis has the expected dimension. -/
theorem exists_bertini_axis :
    ∃ w : Γ(D.L, ⊤), pullbackGlobalSections j D.L w ≠ 0 ∧
      let J := (zeroScheme D.X D.L w).comap j
      (Nonempty J.subscheme → topologicalKrullDim J.subscheme = (m : WithBot ℕ∞)) ∧
      (0 < m → IsIntegral J.subscheme ∧
        SmoothOfRelativeDimension m (J.subschemeι ≫ j ≫ D.toBase)) := by
  obtain ⟨v, hv, hs⟩ := exists_axis_vector D hgen himm j m
  let E := D.pullbackAlong j
  let : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property E.L := E.isInvertible
  refine ⟨D.sectionOf v, hv, ?_⟩
  change let J := (D.divisor v).comap j
         (Nonempty J.subscheme → topologicalKrullDim J.subscheme = (m : WithBot ℕ∞)) ∧
           (0 < m → IsIntegral J.subscheme ∧
             SmoothOfRelativeDimension m (J.subschemeι ≫ j ≫ D.toBase))
  rw [← FamilyDivisors.divisor_pullbackAlong j v]
  exact axis_dimension D j m E.L (E.sectionOf v) hv hs

end AlgebraicGeometry
