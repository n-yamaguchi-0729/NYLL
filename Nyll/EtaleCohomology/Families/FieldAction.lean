/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.SectionStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GaloisEquivariantStalkComparison
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategory.FieldFundamentalGroup.GaloisGroupIso

/-!
# Galois action on the monodromy module over a field

When the chosen algebraic closure is separable, the Galois group
identifies with the fundamental group. Its action on finite sheaves
agrees with the action through automorphisms of the geometric point.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.ConstantSheaf
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

variable {k : Type u} [Field k] (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsSepClosure k K]

/-- The Galois automorphism acts on finite étale fibres by precomposition. -/
theorem galois_element_hom (σ : K ≃ₐ[k] K) :
    (galoisEquivEtaleFundamentalGroup k K K σ).asIso.hom =
      finiteEtaleFiberMap (fieldGaloisPointHom K σ) := by
  have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _ := by
    rw [Algebra.algebraMap_self]
    exact Spec.map_id _
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro q
  apply Subtype.ext
  have he := galoisEquivEtaleFundamentalGroup_apply k K K V σ q q.val
    (by rw [hid]; exact (Category.id_comp _).symm)
  rw [hid, Category.id_comp] at he
  exact he

private theorem conjAut_refl {C : Type*} [Category* C] {A : C} (σ : Aut A) :
    (Iso.refl A).conjAut σ = σ := by
  refine Aut.ext (Iso.ext ?_)
  simp only [Iso.conjAut_apply, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, Iso.refl_hom,
    Category.id_comp, Category.comp_id]

private theorem changePoint_refl {Y : Scheme.{u}} [ConnectedSpace Y] {y : GeometricPoint Y}
    (σ : EtaleFundamentalGroup Y y) :
    etaleFundamentalGroupMulEquiv (Iso.refl (finiteEtaleFiberFunctor y)) σ = σ :=
  conjAut_refl (A := finiteEtaleFiberFunctor y) σ

variable (B : BigEtaleSite.{u}) (hk : B.Contains (Spec (.of k)))
    {F : Sheaf (Spec (.of k)).smallEtaleTopology Ab.{u + 1}}
    (hF : IsFiniteSystem B ⟨Spec (.of k), hk⟩ F)

/-- At the chosen field point, the original stalk is the underlying
abelian group of the monodromy representation. -/
@[expose] noncomputable def fieldModuleIso :
    (smallEtaleStalkAb (specAlgebraMap k K)).obj F ≅
      (sectionModule B ⟨Spec (.of k), hk⟩ (fieldGeometricPoint (k := k) K) hF).obj.obj.obj.V :=
  stalkModuleIso B (Y := ⟨Spec (.of k), hk⟩)
    (Iso.refl (finiteEtaleFiberFunctor (fieldGeometricPoint (k := k) K))) hF

/-- Equivariance of the comparison with the original stalk over the base field. -/
theorem stalkModuleIso_galois (σ : K ≃ₐ[k] K) :
    (fieldGaloisStalkAction K σ).app F ≫ (fieldModuleIso K B hk hF).hom =
      (fieldModuleIso K B hk hF).hom ≫
        ((sectionModule B ⟨Spec (.of k), hk⟩ (fieldGeometricPoint (k := k) K) hF).obj.obj.obj.ρ
          (galoisEquivEtaleFundamentalGroup k K K σ)).asHom := by
  have h := stalkModuleIso_action B (Y := ⟨Spec (.of k), hk⟩)
    (Iso.refl (finiteEtaleFiberFunctor (fieldGeometricPoint (k := k) K)))
    hF (fieldGaloisPointHom K σ) (galoisEquivEtaleFundamentalGroup k K K σ)
    (galois_element_hom K σ)
  erw [changePoint_refl] at h
  exact h

end EtaleCohomology.Families
