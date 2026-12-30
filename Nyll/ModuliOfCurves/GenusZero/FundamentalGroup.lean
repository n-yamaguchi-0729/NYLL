/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.GenusZero.ForgetFiber
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.RationalModelRealization

/-!
# Fundamental groups of the genus-zero forgetful fibers

For a rational configuration with three reference labels in characteristic
zero, use the actual punctured line in the configuration pullback. The
same free pro-p group controls the maximal geometric pro-p quotient and
the geometric kernel in the arithmetic pro-p metabelian quotient.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.GenusZero

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.FreeProC ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.WeightFiltration

universe v

variable {k : Type} [Field k] [CharZero k] {ι : Type v} [Fintype ι] (x : Marking k ι)

local notation "κ" => AlgebraicClosure k
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k κ))
local notation "U" => (rationalConfigurationOpen (boundary x) : Scheme)
local notation "f" => Scheme.Opens.ι (rationalConfigurationOpen (boundary x)) ≫ π k 1
local notation "Y" => (Limits.pullback b f : Scheme)

/-- The rank is two plus the number of labels additional to the frame.
The second comparison identifies the metabelian quotient of this very same
free source with the kernel over the original field. -/
theorem forgetFiber_freeProP
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Y) (p : ℕ) [Fact p.Prime] :
    ∃ D : EpimorphicallyFreeProCGroupOnConvergingSetData.{1, 1} (FiniteGroupClass.pGroup p),
      Cardinal.mk D.basis = ((2 + Fintype.card ι : ℕ) : Cardinal) ∧
      Nonempty (D.carrier ≃ₜ* (Aut (fiber z) ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber z)))) ∧
      Nonempty (MaxSolvQuot D.carrier 2 ≃ₜ*
        (arithmeticProPMetabelianProjection p
          (arithmeticFundamentalGroupHom k κ f
            (z ≫ Limits.pullback.snd b f))).toMonoidHom.ker) := by
  have hs : 0 < (boundary x).card := by
    rw [card_boundary]
    exact Nat.add_pos_left (by decide) _
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_freeProPSource_rationalConfiguration k (boundary x) hs z p
  have hcard : (boundary x).card - 1 = 2 + Fintype.card ι := by
    rw [card_boundary]
    omega
  rw [hcard] at hD
  exact ⟨D, hD, ⟨e⟩, ⟨(topMaxSolvQuotCongr e 2).trans
    (geometricProPMetabelianKernelEquiv k κ U f z p)⟩⟩

end Nyll.ModuliOfCurves.GenusZero
