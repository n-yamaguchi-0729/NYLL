/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FieldAction
public import Nyll.EtaleCohomology.Families.FieldStalk

/-!
# The direct image representation over a field

Identify the monodromy module with Ext cohomology over the geometric
point. The comparison is equivariant and natural in the original sheaf.
-/

public noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology Stacks.Frobenius
open Stacks.ConstantSheaf
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsSepClosure k K] (B : BigEtaleSite.{u}) (hk : B.Contains (Spec (.of k)))
    (X : Over (Spec (.of k))) [QuasiCompact X.hom] [QuasiSeparated X.hom] (i : ℕ)
    {F G : Sheaf X.left.smallEtaleTopology Ab.{u + 1}}
    (hF : IsFiniteSystem B ⟨Spec (.of k), hk⟩
      (((smallEtalePushforwardAb X.hom).rightDerived i).obj F))

/-- The representation attached to a finite higher direct image over a
field has underlying group the cohomology of the geometric fibre. -/
def fieldEquiv :
    (sectionModule B ⟨Spec (.of k), hk⟩ (fieldGeometricPoint (k := k) K) hF).obj.obj.obj.V ≃+
      Sheaf.H.{u + 1} ((smallEtalePullbackAb (pullback.fst X.hom (specAlgebraMap k K))).obj F) i :=
  ((fieldModuleIso K B hk hF).symm ≪≫
    (fieldStalkIso K X i).app F).addCommGroupIsoToAddEquiv

/-- The comparison on the fibres respects all coefficient changes. -/
theorem fieldEquiv_naturality
    (hG : IsFiniteSystem B ⟨Spec (.of k), hk⟩
      (((smallEtalePushforwardAb X.hom).rightDerived i).obj G))
    (a : F ⟶ G)
    (x : (sectionModule B ⟨Spec (.of k), hk⟩ (fieldGeometricPoint (k := k) K) hF).obj.obj.obj.V) :
    fieldEquiv K B hk X i hG
      ((sectionModuleMap B (X := ⟨Spec (.of k), hk⟩) hF hG
        (((smallEtalePushforwardAb X.hom).rightDerived i).map a)
        (fieldGeometricPoint (k := k) K)).hom.hom.hom.hom x) =
    (fieldEquiv K B hk X i hF x).comp (Ext.mk₀
      ((smallEtalePullbackAb (pullback.fst X.hom (specAlgebraMap k K))).map a)) (add_zero i) := by
  let t := Iso.refl (finiteEtaleFiberFunctor (fieldGeometricPoint (k := k) K))
  have hc := compare_via_stalk (fieldModuleIso K B hk hF) ((fieldStalkIso K X i).app F)
    (fieldModuleIso K B hk hG) ((fieldStalkIso K X i).app G)
    (stalkModuleIso_naturality B (Y := ⟨Spec (.of k), hk⟩) t hF hG
      (((smallEtalePushforwardAb X.hom).rightDerived i).map a))
    ((fieldStalkIso K X i).hom.naturality a)
  exact ConcreteCategory.congr_hom hc x

/-- The actual Galois action of the base field is pullback on fibre cohomology. -/
theorem fieldEquiv_action (σ : K ≃ₐ[k] K)
    (x : (sectionModule B ⟨Spec (.of k), hk⟩ (fieldGeometricPoint (k := k) K) hF).obj.obj.obj.V) :
    fieldEquiv K B hk X i hF
        (((sectionModule B ⟨Spec (.of k), hk⟩ (fieldGeometricPoint (k := k) K) hF).obj.obj.obj.ρ
          (galoisEquivEtaleFundamentalGroup k K K σ)).asHom x) =
      etaleCohomologyPullback (galoisBaseChange X K σ)
        ((galoisPullbackAbIso K X σ).hom.app F) i (fieldEquiv K B hk X i hF x) := by
  let u := fieldModuleIso K B hk hF
  let v := (fieldStalkIso K X i).app F
  have hc := compare_via_stalk u v u v (stalkModuleIso_galois K B hk hF σ)
    (fieldStalkIso_action K X σ i F)
  exact ConcreteCategory.congr_hom hc x

end EtaleCohomology.Families
