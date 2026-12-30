/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FiniteMonodromy
public import Nyll.EtaleCohomology.Families.SectionPath

/-!
# Finite cohomology along a path in the base

A comparison on higher direct images gives compatible maps at every
fibre. Naturalities are kept independent of the degrees and coefficient
levels, so they apply to reduction as well as to cup products.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.ConstantSheaf Stacks.EtaleCohomology EtaleCohomology.Classical
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard subsingleton_point_group

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    (B : BigEtaleSite.{u}) (Y : B.Scheme) [ConnectedSpace Y.obj]
    {X T T' : Scheme.{u}} (g : X ⟶ Y.obj) [IsProper g] [Smooth g]
    (hΩ : B.Contains (Spec (.of Ω))) (b : Spec (.of Ω) ⟶ Y.obj)
    (y : GeometricPoint (Spec (.of Ω))) (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X)
    (sq : IsPullback e h g b)
    (hΩ' : B.Contains (Spec (.of Ω'))) (b' : Spec (.of Ω') ⟶ Y.obj)
    (y' : GeometricPoint (Spec (.of Ω'))) (h' : T' ⟶ Spec (.of Ω')) (e' : T' ⟶ X)
    (sq' : IsPullback e' h' g b')
    (t : finiteEtaleFiberFunctor (y.map b) ≅ finiteEtaleFiberFunctor (y'.map b'))
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Γ(X, ⊤)))

/-- Finite-level transport between two fibres of the same family. -/
def fibrePath (i r : ℕ) :
    finiteLevelCohomology T ℓ r i ≃+ finiteLevelCohomology T' ℓ r i :=
  (monodromyEquiv B Y hΩ b y g h e sq hℓ i r).trans
    ((sectionPath B t (isFiniteSystem_level B Y g hℓ i r)).trans
      (monodromyEquiv B Y hΩ' b' y' g h' e' sq' hℓ i r).symm)

/-- Characterizing equality in the monodromy module of the second fibre. -/
theorem monodromyEquiv_fibrePath (i r : ℕ) (z : finiteLevelCohomology T ℓ r i) :
    monodromyEquiv B Y hΩ' b' y' g h' e' sq' hℓ i r
      (fibrePath B Y g hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ i r z) =
    sectionPath B t (isFiniteSystem_level B Y g hℓ i r)
      (monodromyEquiv B Y hΩ b y g h e sq hℓ i r z) := by
  unfold fibrePath
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

variable {i r j s : ℕ}
    (a : ((smallEtalePushforwardAb g).rightDerived i).obj
        ((liftedConstant X).obj (ellPowerCoefficients ℓ r)) ⟶
      ((smallEtalePushforwardAb g).rightDerived j).obj
        ((liftedConstant X).obj (ellPowerCoefficients ℓ s)))
    (u : finiteLevelCohomology T ℓ r i → finiteLevelCohomology T ℓ s j)
    (v : finiteLevelCohomology T' ℓ r i → finiteLevelCohomology T' ℓ s j)
    (hu : ∀ z, levelFibreEquiv b g h e sq ℓ j s (u z) =
      levelFibreEquiv b g h e sq ℓ i r z ≫ (smallEtalePullbackAb b).map a)
    (hv : ∀ z, levelFibreEquiv b' g h' e' sq' ℓ j s (v z) =
      levelFibreEquiv b' g h' e' sq' ℓ i r z ≫ (smallEtalePullbackAb b').map a)

include hu hv in
/-- If a single map of direct images computes the two operations, they
are intertwined by the path. -/
theorem fibrePath_naturality (z : finiteLevelCohomology T ℓ r i) :
    fibrePath B Y g hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ j s (u z) =
      v (fibrePath B Y g hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ i r z) := by
  apply (monodromyEquiv B Y hΩ' b' y' g h' e' sq' hℓ j s).injective
  rw [monodromyEquiv_fibrePath, monodromyEquiv_map B Y hΩ b y g h e sq hℓ i a u hu,
    monodromyEquiv_map B Y hΩ' b' y' g h' e' sq' hℓ i a v hv, monodromyEquiv_fibrePath]
  exact sectionPath_naturality B t (isFiniteSystem_level B Y g hℓ i r)
    (isFiniteSystem_level B Y g hℓ j s) a (monodromyEquiv B Y hΩ b y g h e sq hℓ i r z)

/-- Path transport commutes with the actual reduction maps. -/
theorem fibrePath_reduction (i r : ℕ) (z : finiteLevelCohomology T ℓ (r + 1) i) :
    fibrePath B Y g hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ i r (finiteLevelReduction T ℓ r i z) =
      finiteLevelReduction T' ℓ r i
        (fibrePath B Y g hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ i (r + 1) z) :=
  fibrePath_naturality B Y g hΩ b y h e sq hΩ' b' y' h' e' sq' t hℓ
    (imageReduction g ℓ i r)
    (finiteLevelReduction T ℓ r i) (finiteLevelReduction T' ℓ r i)
    (levelFibreEquiv_reduction b g h e sq ℓ i r)
    (levelFibreEquiv_reduction b' g h' e' sq' ℓ i r) z

end EtaleCohomology.Families
