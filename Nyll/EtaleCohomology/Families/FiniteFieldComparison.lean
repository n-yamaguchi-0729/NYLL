/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FieldComparison
public import Nyll.EtaleCohomology.Families.FibreCoefficients
public import Nyll.EtaleCohomology.Families.FiniteMonodromy

/-!
# Galois comparison for the original finite coefficient groups

The geometric point is defined by a separable algebraic closure. The
finite modules in the monodromy representation are identified with the
cohomology of the geometric fibre, with transition maps and the action
of every field automorphism.
-/

public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.ConstantSheaf EtaleCohomology.Classical
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsSepClosure k K] (B : BigEtaleSite.{u}) (hk : B.Contains (Spec (.of k)))
    (X : Over (Spec (.of k))) [IsProper X.hom] [Smooth X.hom]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Γ(X.left, ⊤))) (i : ℕ)

-- Compose the two changes of coefficients using only their underlying
-- additive structures.
private def composeComparison {A M C : Type*} [Add A] [Add M] [Add C]
    (e : A ≃+ M) (f : M ≃+ C) : A ≃+ C :=
  e.trans f

/-- The actual cyclic coefficient cohomology of the geometric fibre. -/
def finiteFieldEquiv (r : ℕ) :
    (sectionModule B ⟨_, hk⟩ (fieldGeometricPoint K)
      (isFiniteSystem_level B ⟨_, hk⟩ X.hom hℓ i r)).obj.obj.obj.V ≃+
    finiteLevelCohomology (fieldBaseChange X K) ℓ r i :=
  composeComparison
    (fieldEquiv K B hk X i (isFiniteSystem_level B ⟨_, hk⟩ X.hom hℓ i r))
    (fibreCoefficientEquiv (pullback.fst X.hom (specAlgebraMap k K)) i (ellPowerCoefficients ℓ r))

/-- Comparison with the original coefficient transition maps. -/
theorem finiteFieldEquiv_reduction (r : ℕ)
    (x : (sectionModule B ⟨_, hk⟩ (fieldGeometricPoint K)
      (isFiniteSystem_level B ⟨_, hk⟩ X.hom hℓ i (r + 1))).obj.obj.obj.V) :
    finiteFieldEquiv K B hk X hℓ i r
      ((sectionModuleMap B (isFiniteSystem_level B ⟨_, hk⟩ X.hom hℓ i (r + 1))
        (isFiniteSystem_level B ⟨_, hk⟩ X.hom hℓ i r) (imageReduction X.hom ℓ i r)
        (fieldGeometricPoint K)).hom.hom.hom.hom x) =
    finiteLevelReduction (fieldBaseChange X K) ℓ r i
      (finiteFieldEquiv K B hk X hℓ i (r + 1) x) := by
  have h := fieldEquiv_naturality K B hk X i
    (isFiniteSystem_level B ⟨_, hk⟩ X.hom hℓ i (r + 1))
    (isFiniteSystem_level B ⟨_, hk⟩ X.hom hℓ i r)
    ((liftedConstant X.left).map (AddCommGrpCat.ofHom (ellPowerReduction ℓ r))) x
  refine (congrArg (fibreCoefficientEquiv (pullback.fst X.hom (specAlgebraMap k K)) i
    (ellPowerCoefficients ℓ r)) h).trans ?_
  exact fibreCoefficientEquiv_naturality (pullback.fst X.hom (specAlgebraMap k K)) i
    (ellPowerCoefficients ℓ (r + 1)) (ellPowerCoefficients ℓ r)
    (AddCommGrpCat.ofHom (ellPowerReduction ℓ r))
    (fieldEquiv K B hk X i (isFiniteSystem_level B ⟨_, hk⟩ X.hom hℓ i (r + 1)) x)

/-- Every Galois automorphism acts by pullback on the original finite groups. -/
theorem finiteFieldEquiv_action (σ : K ≃ₐ[k] K) (r : ℕ)
    (x : (sectionModule B ⟨_, hk⟩ (fieldGeometricPoint K)
      (isFiniteSystem_level B ⟨_, hk⟩ X.hom hℓ i r)).obj.obj.obj.V) :
    finiteFieldEquiv K B hk X hℓ i r
      (((sectionModule B ⟨_, hk⟩ (fieldGeometricPoint K)
        (isFiniteSystem_level B ⟨_, hk⟩ X.hom hℓ i r)).obj.obj.obj.ρ
          (galoisEquivEtaleFundamentalGroup k K K σ)).asHom x) =
    finiteLevelCohomologyPullback ℓ (galoisBaseChange X K σ) r i
      (finiteFieldEquiv K B hk X hℓ i r x) := by
  have h := fieldEquiv_action K B hk X i
    (isFiniteSystem_level B ⟨_, hk⟩ X.hom hℓ i r) σ x
  refine (congrArg (fibreCoefficientEquiv (pullback.fst X.hom (specAlgebraMap k K)) i
    (ellPowerCoefficients ℓ r)) h).trans ?_
  exact fibreCoefficientEquiv_pullback (T := fieldBaseChange X K)
    (pullback.fst X.hom (specAlgebraMap k K)) i (ellPowerCoefficients ℓ r)
    (galoisBaseChange X K σ)
    (galoisBaseChange_comp_fst X K σ).symm
    (fieldEquiv K B hk X i (isFiniteSystem_level B ⟨_, hk⟩ X.hom hℓ i r) x)

end EtaleCohomology.Families
