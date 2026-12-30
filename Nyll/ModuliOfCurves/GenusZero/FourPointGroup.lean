/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.GenusZero.FundamentalGroup
public import Nyll.ModuliOfCurves.GenusZero.ThreePunctures
public import Nyll.ModuliOfCurves.Monodromy.Comparison

/-!
# The geometric pro-p group of the normalized four-point scheme

The statement applies to the principal open, to its explicit localization
and to any model equipped with an isomorphism to the normalized chart.
The proof transports the geometric point with this isomorphism.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.GenusZero

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.FiniteEtale (fiber)
open ProCGroups ProCGroups.FreeProC ProCGroups.ProC Monodromy

variable {k : Type} [Field k] [CharZero k]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

/-- Every geometric point on the normalized four-point scheme in characteristic
zero has a free maximal pro-p quotient of rank two. -/
theorem fourPoint_freeProP {X : Over (Spec (.of k))}
    (e : X ≅ normalized (Spec (.of k)) (Fin 1))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ pullback b X.hom)
    (p : ℕ) [Fact p.Prime] :
    ∃ D : EpimorphicallyFreeProCGroupOnConvergingSetData.{1, 1} (FiniteGroupClass.pGroup p),
      Cardinal.mk D.basis = 2 ∧
      Nonempty (D.carrier ≃ₜ* (Aut (fiber z) ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber z)))) := by
  let E := e ≪≫ normalizedTripleIso k
  let w := z ≫ (compareFibers b E).hom
  let : ConnectedSpace ↑(pullback b (tripleFiber k).hom : Scheme) :=
    rationalConfigurationBaseChange_connectedSpace k (AlgebraicClosure k) (boundary (triple k))
  obtain ⟨D, hD, ⟨a⟩, _⟩ := forgetFiber_freeProP (triple k) w p
  rw [Fintype.card_fin, Nat.add_zero, Nat.cast_ofNat] at hD
  exact ⟨D, hD, ⟨a.trans (compareProP b E z p).symm⟩⟩

end Nyll.ModuliOfCurves.GenusZero
