/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.StalkFibreComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GaloisModuleHigherDirectImageStalk
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.DerivedGlobalSectionsCohomology

/-!
# Galois-equivariant comparison over a field

For an algebraically closed separable extension, use the two inputs
of the stalk theorem (Stacks 03Q9) before deriving the comparison. The
target is then directly the Ext-model cohomology on the geometric
fibre. This identifies its Galois action with pullback along the
automorphism of the fibre.
-/

public noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology Stacks.Frobenius
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra.IsSeparable k K] (X : Over (Spec (.of k)))
    [QuasiCompact X.hom] [QuasiSeparated X.hom]

private theorem acyclic_field_pullback
    (I : Sheaf X.left.smallEtaleTopology Ab.{u + 1}) [Injective I] (n : ℕ) :
    Subsingleton (Sheaf.H.{u + 1} ((smallEtalePullbackAb
      (pullback.fst X.hom (specAlgebraMap k K))).obj I) (n + 1)) :=
  (Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{0, u, u + 1}
    (fieldBaseChange X K).smallEtaleTopology _ _).mpr
    (acyclic_fieldBaseChangePullbackAb_of_injective K X I inferInstance _ (Nat.succ_pos n))

/-- The stalk of each direct image as the cohomology of the geometric fibre. -/
def fieldStalkIso (i : ℕ) :
    (smallEtalePushforwardAb X.hom).rightDerived i ⋙ smallEtaleStalkAb (specAlgebraMap k K) ≅
      smallEtalePullbackAb (pullback.fst X.hom (specAlgebraMap k K)) ⋙
        extFunctorObj (sectionSource (fieldBaseChange X K)) i :=
  have := isIso_fibreComparisonNatTrans K X
  stalkFibreIso X.hom (pullback.fst X.hom (specAlgebraMap k K))
    (smallEtaleStalkAb (specAlgebraMap k K)) (asIso (fibreComparisonNatTrans K X))
    (acyclic_field_pullback K X) i

/-- The action on the stalk is pullback along the corresponding field automorphism. -/
theorem fieldStalkIso_action (σ : K ≃ₐ[k] K) (i : ℕ)
    (F : Sheaf X.left.smallEtaleTopology Ab.{u + 1}) :
    (fieldGaloisStalkAction K σ).app (((smallEtalePushforwardAb X.hom).rightDerived i).obj F) ≫
        (fieldStalkIso K X i).hom.app F =
      (fieldStalkIso K X i).hom.app F ≫
        AddCommGrpCat.ofHom (etaleCohomologyPullback (galoisBaseChange X K σ)
          ((galoisPullbackAbIso K X σ).hom.app F) i) := by
  have := isIso_fibreComparisonNatTrans K X
  exact stalkFibreIso_action X.hom (pullback.fst X.hom (specAlgebraMap k K))
    (smallEtaleStalkAb (specAlgebraMap k K)) (asIso (fibreComparisonNatTrans K X))
    (acyclic_field_pullback K X) (fieldGaloisStalkAction K σ) (galoisBaseChange X K σ)
    (galoisPullbackAbIso K X σ).hom (galoisStalkAction_comp_fibreComparisonNatTrans K X σ) i F

end EtaleCohomology.Families
