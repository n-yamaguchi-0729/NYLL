/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteTransport
public import Nyll.EtaleCohomology.Classical.FiniteLevelLinearity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LAdicFrobeniusLevel

/-!
# Comparison with canonical geometric Frobenius at a finite level

For a proper scheme the geometric Frobenius of the compact support
complex acts by restriction on self-extensions of the coefficient unit.
The identification of the pulled-back unit can be chosen to agree with
this description because scalar endomorphisms act centrally on Ext.
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.Frobenius Stacks.EtaleCohomology EtaleCohomology.Classical

namespace EtaleCohomology

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

/-- The finite Yoneda comparison respects the specific constant-unit
isomorphism used to define restriction in Stacks. -/
theorem finiteLevelYonedaEquiv_constantExtRestriction {Y : Scheme.{u}} (g : Y ⟶ Y)
    (ℓ : ℕ) [Fact ℓ.Prime] (n i : ℕ) (x : finiteLevelCohomology Y ℓ n i) :
    constantExtRestriction (ZMod (ℓ ^ (n + 1))) g i (finiteLevelYonedaEquiv Y ℓ n i x) =
      finiteLevelYonedaEquiv Y ℓ n i (finiteLevelCohomologyPullback ℓ g n i x) := by
  let e := (constantInverseImageIso (ZMod (ℓ ^ (n + 1))) g).symm
  have ht := transportsExt_finiteLevelYonedaEquiv ℓ n g i e.hom x
  rw [constantExtRestriction_apply, Ext.comp_assoc_of_third_deg_zero]
  exact (transportsExt_iff_selfExtCoordinates e _ _).mp ht

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)
    [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
        (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
      HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [Fact ℓ.Prime] [IsNoetherian X.obj]

variable {k : Type u} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [IsProper f]
    (kbar : Type u) [Field kbar] [Algebra k kbar]
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- An adic-linear isomorphism intertwining geometric Frobenius on
the two finite coefficient models, for every proper scheme. -/
theorem exists_finiteLevel_frobenius_equiv (i n : ℕ) :
    ∃ e : finiteLevelCohomology (fieldBaseChange (Over.mk f) kbar) ℓ n i ≃ₗ[ℤ_[ℓ]]
        (geometricCompactSupportPadicCohomology B X ℓ f (CompactificationOf.ofProper f) kbar
          i).obj (LAdicSheaf.padicLevel B X ℓ (LAdicSheaf.constantSystem B X ℓ) n),
      ∀ x, e (finiteLevelCohomologyPullback ℓ
        (geometricFrobeniusBaseChange (Over.mk f) kbar p q hcard) n i x) =
        (canonicalCompactSupportFrobeniusGroup.{u, 0} ℤ_[ℓ] f (CompactificationOf.ofProper f)
          kbar p q hcard ((padicCoefficientComplex B X ℓ).obj
            (LAdicSheaf.padicLevel B X ℓ (LAdicSheaf.constantSystem B X ℓ) n)) i).hom (e x) := by
  obtain ⟨Φ, hΦ⟩ := LAdicSheaf.exists_addEquiv_constantLevel_frobenius B X ℓ f kbar p q hcard i n
  let Y := fieldBaseChange (Over.mk f) kbar
  let g := geometricFrobeniusBaseChange (Over.mk f) kbar p q hcard
  let a := (finiteLevelYonedaEquiv Y ℓ n i).trans Φ.symm
  refine ⟨{ a with map_smul' := map_smul_finiteLevelCohomology a.toAddMonoidHom }, ?_⟩
  intro x
  apply Φ.injective
  have he (v : finiteLevelCohomology Y ℓ n i) : Φ (a v) = finiteLevelYonedaEquiv Y ℓ n i v :=
    Φ.apply_symm_apply _
  exact (he _).trans ((finiteLevelYonedaEquiv_constantExtRestriction g ℓ n i x).symm.trans
    ((congrArg (constantExtRestriction (ZMod (ℓ ^ (n + 1))) g i) (he x).symm).trans
      (hΦ (a x)).symm))

end EtaleCohomology
