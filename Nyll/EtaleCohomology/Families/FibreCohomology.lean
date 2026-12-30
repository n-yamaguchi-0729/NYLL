/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FibreEvaluation
public import Nyll.EtaleCohomology.Classical.AdicPullback

/-!
# Finite-level restriction to a proper fibre

Identify the fibre of each higher direct image with the original
finite-level cohomology group. Over an affine curve the surjectivity
of the edge map now computes the image of fibre restriction.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.EtaleCohomology EtaleCohomology.Classical
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard liftAdditive

/-- The coefficient transition on a higher direct image. -/
abbrev imageReduction {X Y : Scheme.{u}} (g : X ⟶ Y) (ℓ i r : ℕ) :=
  ((smallEtalePushforwardAb g).rightDerived i).map
    ((liftedConstant X).map (AddCommGrpCat.ofHom (ellPowerReduction ℓ r)))

-- Compare the coefficient objects before applying the functors in
-- the base change square.
private theorem isIso_app_of_eq {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (α : F ⟶ G) {M N : C} (h : IsIso (α.app M)) (e : M = N) :
    IsIso (α.app N) :=
  e ▸ h

/-- Proper base change at the cyclic coefficient group used by NYLL. -/
theorem level_baseChange {X Y Z T : Scheme.{u}} (b : Z ⟶ Y) (g : X ⟶ Y) [IsProper g]
    (h : T ⟶ Z) (e : T ⟶ X) (sq : IsPullback e h g b)
    (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ) :
    IsIso ((constantBaseChange b g h e sq.w.symm i).app (ellPowerCoefficients ℓ r)) :=
  isIso_app_of_eq (constantBaseChange b g h e sq.w.symm i)
    (isIso_constantBaseChange b g h e sq (ZMod (ℓ ^ (r + 1)))
      (pow_pos (Fact.out : ℓ.Prime).pos (r + 1)) (ZMod.natCast_self _) i) rfl

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X Y T : Scheme.{u}}
    (b : Spec (.of Ω) ⟶ Y) (g : X ⟶ Y) [IsProper g]
    (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X) (sq : IsPullback e h g b)
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

/-- Proper base change in the coefficient convention of finite levels. -/
def levelFibreEquiv (r : ℕ) :
    finiteLevelCohomology T ℓ r i ≃+ fibreSections b g i (ellPowerCoefficients ℓ r) :=
  have := level_baseChange b g h e sq ℓ i r
  fibreEquiv b g h e sq.w.symm i _

/-- The identification is natural even between different finite levels. -/
theorem levelFibreEquiv_reduction (r : ℕ) (x : finiteLevelCohomology T ℓ (r + 1) i) :
    levelFibreEquiv b g h e sq ℓ i r (finiteLevelReduction T ℓ r i x) =
      levelFibreEquiv b g h e sq ℓ i (r + 1) x ≫ (smallEtalePullbackAb b).map
        (imageReduction g ℓ i r) := by
  have := level_baseChange b g h e sq ℓ i r
  have := level_baseChange b g h e sq ℓ i (r + 1)
  exact fibreEquiv_naturality b g h e sq.w.symm i (ellPowerCoefficients ℓ (r + 1))
    (ellPowerCoefficients ℓ r) (AddCommGrpCat.ofHom (ellPowerReduction ℓ r)) x

/-- Evaluation on a restricted class uses the same edge map as the
surjectivity theorem for an affine curve. -/
theorem levelFibreEquiv_pullback (r : ℕ) (x : finiteLevelCohomology X ℓ r i) :
    levelFibreEquiv b g h e sq ℓ i r (finiteLevelCohomologyPullback ℓ e r i x) =
      pullSection b (edgeMap g i ((liftedConstant X).obj (ellPowerCoefficients ℓ r))
        (smallEtaleSheafHUliftAddEquiv X _ i x)) := by
  have := level_baseChange b g h e sq ℓ i r
  exact fibreEquiv_pullback b g h e sq.w.symm i (ellPowerCoefficients ℓ r) x

omit [Fact ℓ.Prime] in
private theorem liftedConstant_torsion (X : Scheme.{u}) (r : ℕ) :
    ℓ ^ (r + 1) • 𝟙 ((liftedConstant X).obj (ellPowerCoefficients ℓ r)) = 0 := by
  let C := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}
  have : C.Additive := Functor.additive_of_preserves_binary_products C
  apply Scheme.nsmul_id_obj_eq_zero
    (sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u})
  apply Scheme.nsmul_id_obj_eq_zero C
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
  exact ZModModule.char_nsmul_eq_zero (ℓ ^ (r + 1)) x

/-- Over an affine curve, a class on the fibre extends to the total
space exactly when its value extends to a section on the base. -/
theorem mem_range_finiteLevel_fibre_iff {k : Type u} [Field k] [IsSepClosed k]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsAffine Y]
    (hd : topologicalKrullDim Y ≤ (1 : ℕ)) (r : ℕ) (x : finiteLevelCohomology T ℓ r i) :
    x ∈ LinearMap.range (finiteLevelCohomologyPullback ℓ e r i) ↔
      levelFibreEquiv b g h e sq ℓ i r x ∈ Set.range (pullSection b) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, (levelFibreEquiv_pullback b g h e sq ℓ i r a).symm⟩
  rintro ⟨s, hs⟩
  let A := ellPowerCoefficients.{u} ℓ r
  obtain ⟨z, hz⟩ := surjective_edgeMap_of_affineCurve g p hd
    (pow_pos (Fact.out : ℓ.Prime).pos (r + 1)) ((liftedConstant X).obj A)
    (liftedConstant_torsion ℓ X r) i s
  obtain ⟨a, ha⟩ := (smallEtaleSheafHUliftAddEquiv X
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) i).surjective z
  refine ⟨a, (levelFibreEquiv b g h e sq ℓ i r).injective ?_⟩
  have hs' := (congrArg (edgeMap g i ((liftedConstant X).obj A)) ha).trans hz
  exact (levelFibreEquiv_pullback b g h e sq ℓ i r a).trans
    ((congrArg (pullSection b) hs').trans hs)

end EtaleCohomology.Families
