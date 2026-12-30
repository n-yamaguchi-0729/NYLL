/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GeometricArithmeticExactSequence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.BasePointChangeEquivalence

/-!
# Geometric monodromy at a chosen arithmetic base point

The image of the geometric fundamental group is the arithmetic kernel
after transport by any étale path. This lets the arithmetic and geometric
fibres used to define the representations be chosen independently.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace EtaleCohomology.Families

section

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y] (f : X ⟶ Y)
    {x x' : GeometricPoint X}

private theorem map_eq_one_iff (g : EtaleFundamentalGroup X x) :
    etaleFundamentalGroupMap f x g = 1 ↔ ∀ (V : FiniteEtaleOver Y)
      (v : (finiteEtaleFiberFunctor x).obj ((finiteEtaleBaseChange f).obj V)),
      (g.asIso.app ((finiteEtaleBaseChange f).obj V)).hom v = v := by
  constructor
  · intro h V v
    apply (finiteEtaleFiberProjectionEquiv f x V).injective
    have hv := etaleFundamentalGroupMap_finiteEtaleFiberProjection f x V g v
    rw [h] at hv
    exact hv
  intro h
  apply Aut.ext
  ext V v
  obtain ⟨w, rfl⟩ := (finiteEtaleFiberProjectionEquiv f x V).surjective v
  have hw := etaleFundamentalGroupMap_finiteEtaleFiberProjection f x V g w
  rw [h V w] at hw
  exact hw.symm

private theorem map_eq_one_of_path
    (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor x')
    (g : EtaleFundamentalGroup X x) (hg : etaleFundamentalGroupMap f x g = 1) :
    etaleFundamentalGroupMap f x' (etaleFundamentalGroupMulEquiv t g) = 1 := by
  rw [map_eq_one_iff] at hg ⊢
  intro V v
  refine (Stacks.FundamentalGroup.conjAut_app_apply_inv t g _ v).trans ?_
  rw [hg V, Iso.inv_hom_id_app_apply]

/-- The kernel of the map on fundamental groups is invariant under
change of base point on the source. -/
theorem map_basePointHom_eq_one_iff
    (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor x')
    (g : EtaleFundamentalGroup X x') :
    etaleFundamentalGroupMap f x (etaleFundamentalGroupBasePointHom t g) = 1 ↔
      etaleFundamentalGroupMap f x' g = 1 := by
  constructor
  · intro h
    have h' := map_eq_one_of_path f t _ h
    rwa [etaleFundamentalGroupMulEquiv_basePointHom] at h'
  exact map_eq_one_of_path f t.symm g

end

/-- Exactness at any chosen arithmetic base point, with the homomorphism
induced by an arbitrary path to the image of the geometric base point. -/
theorem geometric_range_eq_ker (k K : Type u) [Field k] [Field K] [Algebra k K]
    [IsAlgClosure k K] {X : Scheme.{u}} [ConnectedSpace X] [CompactSpace X]
    [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k)) (x : GeometricPoint X)
    [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))]
    (z : GeometricPoint (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
    (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor
      (z.map (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))) :
    ((etaleFundamentalGroupBasePointHom t).toMonoidHom.comp
      (etaleFundamentalGroupMap
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) z).toMonoidHom).range =
    (etaleFundamentalGroupMap f x).toMonoidHom.ker := by
  let p := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  have he : (etaleFundamentalGroupMap p z).toMonoidHom.range =
      (etaleFundamentalGroupMap f (z.map p)).toMonoidHom.ker :=
    (shortExact_etaleFundamentalGroupMap_isAlgClosure k K f z).2.1
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨u, rfl⟩
    apply (map_basePointHom_eq_one_iff f t (etaleFundamentalGroupMap p z u)).mpr
    exact show etaleFundamentalGroupMap p z u ∈
        (etaleFundamentalGroupMap f (z.map p)).toMonoidHom.ker from by
      rw [← he]
      exact ⟨u, rfl⟩
  intro hg
  obtain ⟨v, rfl⟩ := (etaleFundamentalGroupContinuousMulEquiv t).symm.surjective g
  have hv : v ∈ (etaleFundamentalGroupMap f (z.map p)).toMonoidHom.ker :=
    (map_basePointHom_eq_one_iff f t v).mp hg
  rw [← he] at hv
  obtain ⟨u, rfl⟩ := hv
  exact ⟨u, rfl⟩

end EtaleCohomology.Families
