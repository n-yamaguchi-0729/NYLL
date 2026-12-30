/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.AmpleRestriction
public import Nyll.SchemeTheory.ProjectiveSpace.AmpleComplement
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.BertiniAxis
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SmoothEquidimensionalOverField
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmoothIrreducibleMember
import StacksFrontier.AlgebraicGeometry.RelativeSerreVanishing.Basic

/-!
# Smooth members of high powers of a prescribed ample line bundle

Use the projective embedding attached to each sufficiently high power
and retain its comparison with the original bundle. Bertini produces
a nonzero section of the pullback of the twist. The dimension formula
for effective Cartier divisors determines its relative dimension.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AmpleProjectiveImmersion Stacks.Bertini.ProjectiveSubscheme
open Stacks.AlgebraicGeometry.RelativeSerreVanishing

namespace AlgebraicGeometry

open Scheme.Modules

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (m : ℕ) [SmoothOfRelativeDimension (m + 1) p]

include p

omit [IsAlgClosed k] in
private theorem smooth_ample_member_dimension (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (hs : s ≠ 0)
    (h : Smooth ((zeroScheme X L s).subschemeι ≫ p))
    (hi : IrreducibleSpace (zeroScheme X L s).subscheme) :
    SmoothOfRelativeDimension m ((zeroScheme X L s).subschemeι ≫ p) := by
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (m + 1) p
  have he := Stacks.Chow.topologicalKrullDim_zeroScheme_eq_of_ne_zero
    (show X ⟶ (Stacks.Chow.fieldChowSituation k).S from p) L s hs hd
  exact smoothOfRelativeDimension_of_equidimensional k _ (.of_preirreducibleSpace _) m he

/-- The first section cuts out a smooth integral member. On this member
a second section of the same system cuts out an axis of dimension one
less, smooth and integral if its expected dimension is positive. -/
theorem exists_smooth_section_and_axis_of_isAmple (hm : 0 < m)
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (M : X.Modules) (hM : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M)
        (s : Γ(M, ⊤)),
        Nonempty (L.tensorPow d ≅ M) ∧ s ≠ 0 ∧
        IsIntegral (@zeroScheme X M hM s).subscheme ∧
        SmoothOfRelativeDimension m ((@zeroScheme X M hM s).subschemeι ≫ p) ∧
        let j := (@zeroScheme X M hM s).subschemeι
        ∃ w : Γ(M, ⊤), pullbackGlobalSections j M w ≠ 0 ∧
          let J := (@zeroScheme X M hM w).comap j
          (Nonempty J.subscheme → topologicalKrullDim J.subscheme = ((m - 1 : ℕ) : WithBot ℕ∞)) ∧
          (0 < m - 1 → IsIntegral J.subscheme ∧
            SmoothOfRelativeDimension (m - 1) (J.subschemeι ≫ j ≫ p)) := by
  let : Stacks.Ample.IsInvertibleModule X L := hL.stacksLine
  obtain ⟨d₀, hd₀, h⟩ :=
    exists_isClosedImmersion_projectiveSpaceOver_of_isAmple
      p L ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr ha)
  refine ⟨d₀, hd₀, fun d hd => ?_⟩
  obtain ⟨n, i, hi, he, ⟨e⟩⟩ := h d hd
  let D := family i
  have hp : D.toBase = p := by
    rw [Stacks.HProjective.over_projectiveSpaceOver] at he
    exact he
  have : Smooth D.toBase := hp.symm ▸ SmoothOfRelativeDimension.smooth (m + 1) p
  have : IsProper D.toBase := hp.symm ▸ ‹IsProper p›
  have hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim D.X := by
    change (2 : WithBot ℕ∞) ≤ topologicalKrullDim X
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (m + 1) p]
    exact_mod_cast (show 2 ≤ m + 1 by omega)
  obtain ⟨v, hv, hs, hirr⟩ := D.exists_smooth_irreducibleSpace_divisor
    (family_generates i) (family_isImmersive i) hdim
  obtain ⟨e₀⟩ := nonempty_tensorPowModule_iso L d
  let b : L.tensorPow d ≅ D.L := e₀.symm ≪≫ e ≪≫
    (Scheme.Modules.pullbackComp i (projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of k)))).app
      (twistingSheafAtUniverse n)
  let : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D.L := D.isInvertible
  rw [hp] at hs
  have hi' := isIntegral_of_smooth_of_preconnectedSpace ((D.divisor v).subschemeι ≫ p)
  have hd' := smooth_ample_member_dimension p m D.L (D.sectionOf v) hv hs hirr
  refine ⟨D.L, D.isInvertible, D.sectionOf v, ⟨b⟩, hv, hi', hd', ?_⟩
  have : SmoothOfRelativeDimension (m - 1 + 1) ((D.divisor v).subschemeι ≫ D.toBase) := by
    rw [hp, Nat.sub_add_cancel hm]
    exact hd'
  have ht := exists_bertini_axis D (family_generates i) (family_isImmersive i)
    (D.divisor v).subschemeι (m - 1)
  rw [hp] at ht
  exact ht

/-- In dimension at least two, every sufficiently large power of an ample
line bundle has a representative with a smooth integral zero scheme of
the expected relative dimension. The representative is identified with
the natural tensor power by an actual isomorphism. -/
theorem exists_smooth_integral_section_of_isAmple (hm : 0 < m)
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (M : X.Modules) (hM : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M)
        (s : Γ(M, ⊤)),
        Nonempty (L.tensorPow d ≅ M) ∧ s ≠ 0 ∧
        IsIntegral (@zeroScheme X M hM s).subscheme ∧
        SmoothOfRelativeDimension m ((@zeroScheme X M hM s).subschemeι ≫ p) := by
  obtain ⟨d₀, hd₀, h⟩ := exists_smooth_section_and_axis_of_isAmple p m hm hL ha
  refine ⟨d₀, hd₀, fun d hd => ?_⟩
  obtain ⟨M, hM, s, e, hs, hi, hdim, -⟩ := h d hd
  exact ⟨M, hM, s, e, hs, hi, hdim⟩

end AlgebraicGeometry
