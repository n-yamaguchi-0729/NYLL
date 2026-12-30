/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Nyll.EtaleFundamentalGroups.GenericTensor.FilteredColimit.CategoricalDescent
public import Nyll.EtaleFundamentalGroups.GenericTensor.FilteredColimit.NativeTensorCorrespondence
public import Nyll.EtaleFundamentalGroups.GenericTensor.FilteredColimit.NativeTensorDescent
public import Nyll.EtaleFundamentalGroups.GenericTensor.FilteredColimit.FiniteFieldTensorDiagram

/-!
# Map descent to an actual finite constant extension

Descend through the pushout models while retaining the original tensor
actions. Their comparison maps recover the literal field inclusions.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.CategoricalTensorDescent
open scoped TensorProduct

universe u

namespace EtaleFundamentalGroups

/-- Native Hom descent preserves the literal coefficient square. -/
theorem exists_finiteIntermediateField_tensorProduct_algHom
    (k L R B D : Type u) [Field k] [Field L]
    [CommRing R] [CommRing B] [CommRing D]
    [Algebra k L] [Algebra k R] [Algebra.IsAlgebraic k L]
    [Algebra R B] [Algebra R D]
    [Algebra.FinitePresentation R B]
    (e : ((R ⊗[k] L) ⊗[R] B) →ₐ[R ⊗[k] L] ((R ⊗[k] L) ⊗[R] D)) :
    ∃ F : IntermediateField k L, FiniteDimensional k F ∧
      ∃ eF : ((R ⊗[k] F.toSubalgebra) ⊗[R] B) →ₐ[R ⊗[k] F.toSubalgebra]
        ((R ⊗[k] F.toSubalgebra) ⊗[R] D),
        (Algebra.TensorProduct.map
            (Algebra.TensorProduct.map (R := k) (S := R) (AlgHom.id R R) F.val)
            (AlgHom.id R D)).comp (eF.restrictScalars R) =
          (e.restrictScalars R).comp
            (Algebra.TensorProduct.map
              (Algebra.TensorProduct.map (R := k) (S := R) (AlgHom.id R R) F.val)
              (AlgHom.id R B)) := by
  let F := finiteIntermediateFieldTensorDiagram k L R
  let c := finiteIntermediateFieldTensorCocone k L R
  let B₀ := CommRingCat.mkUnder (CommRingCat.of R) B
  let D₀ := CommRingCat.mkUnder (CommRingCat.of R) D
  let : IsFinitelyPresentable.{u} B₀ :=
    CommRingCat.isFinitelyPresentable_under (CommRingCat.of R) B₀
      (CategoricalTensor.native_finitePresentation (CommAlgCat.of R B))
  obtain ⟨i, fi, hf⟩ := exists_hom_stage B₀ D₀ F c
    (finiteIntermediateFieldTensorCoconeIsColimit k L R)
    (NativeTensorDescent.homEquiv R (R ⊗[k] L) B D e)
  obtain ⟨eF, heF⟩ := (NativeTensorDescent.homEquiv R (R ⊗[k] i.val.toSubalgebra) B D).surjective fi
  have square := extend_leg (c.ι.app i) fi
  rw [hf, ← heF] at square
  let q : (R ⊗[k] i.val.toSubalgebra) →ₐ[R] (R ⊗[k] L) :=
    Algebra.TensorProduct.map (R := k) (S := R) (AlgHom.id R R) i.val.val
  exact ⟨i.val, i.property, eF,
    NativeTensorDescent.hom_square (S := R ⊗[k] i.val.toSubalgebra) R (R ⊗[k] L) B D q eF e square⟩

private abbrev HasNativeIsoStage (R S T B D : Type u)
    [CommRing R] [CommRing S] [CommRing T] [CommRing B] [CommRing D]
    [Algebra R S] [Algebra R T] [Algebra R B] [Algebra R D]
    (q : S →ₐ[R] T) (g : (T ⊗[R] B) ≃ₐ[T] (T ⊗[R] D)) : Prop :=
  ∃ f : (S ⊗[R] B) ≃ₐ[S] (S ⊗[R] D),
    (Algebra.TensorProduct.map q (AlgHom.id R D)).comp (f.toAlgHom.restrictScalars R) =
        (g.toAlgHom.restrictScalars R).comp (Algebra.TensorProduct.map q (AlgHom.id R B)) ∧
    (Algebra.TensorProduct.map q (AlgHom.id R B)).comp (f.symm.toAlgHom.restrictScalars R) =
        (g.symm.toAlgHom.restrictScalars R).comp (Algebra.TensorProduct.map q (AlgHom.id R D))

private theorem nativeIsoStage_of_model (R S T B D : Type u)
    [CommRing R] [CommRing S] [CommRing T] [CommRing B] [CommRing D]
    [Algebra R S] [Algebra R T] [Algebra R B] [Algebra R D]
    (q : S →ₐ[R] T) (g : (T ⊗[R] B) ≃ₐ[T] (T ⊗[R] D))
    (ei : model (CommRingCat.mkUnder (CommRingCat.of R) S)
          (CommRingCat.mkUnder (CommRingCat.of R) B) ≅
        model (CommRingCat.mkUnder (CommRingCat.of R) S)
          (CommRingCat.mkUnder (CommRingCat.of R) D))
    (hf : extend (AlgHom.toUnder (R := CommRingCat.of R) q) ei.hom =
      (NativeTensorDescent.isoEquiv R T B D g).hom)
    (hi : extend (AlgHom.toUnder (R := CommRingCat.of R) q) ei.inv =
      (NativeTensorDescent.isoEquiv R T B D g).inv) :
    HasNativeIsoStage R S T B D q g := by
  obtain ⟨f, he⟩ := (NativeTensorDescent.isoEquiv R S B D).surjective ei
  let q₀ := AlgHom.toUnder (R := CommRingCat.of R) q
  have forward := extend_leg q₀ ei.hom
  have inverse := extend_leg q₀ ei.inv
  rw [hf, ← he] at forward
  rw [hi, ← he] at inverse
  exact ⟨f, NativeTensorDescent.hom_square R T B D q f.toAlgHom g.toAlgHom forward,
    NativeTensorDescent.hom_square R T D B q f.symm.toAlgHom g.symm.toAlgHom inverse⟩

private theorem exists_finiteField_isoStage
    (k L R B D : Type u) [Field k] [Field L]
    [CommRing R] [CommRing B] [CommRing D]
    [Algebra k L] [Algebra k R] [Algebra.IsAlgebraic k L]
    [Algebra R B] [Algebra R D]
    [Algebra.FinitePresentation R B] [Algebra.FinitePresentation R D]
    (e : ((R ⊗[k] L) ⊗[R] B) ≃ₐ[R ⊗[k] L] ((R ⊗[k] L) ⊗[R] D)) :
    ∃ F : IntermediateField k L, FiniteDimensional k F ∧
      HasNativeIsoStage R (R ⊗[k] F.toSubalgebra) (R ⊗[k] L) B D
        (Algebra.TensorProduct.map (R := k) (S := R) (AlgHom.id R R) F.val) e := by
  let F := finiteIntermediateFieldTensorDiagram k L R
  let c := finiteIntermediateFieldTensorCocone k L R
  let B₀ := CommRingCat.mkUnder (CommRingCat.of R) B
  let D₀ := CommRingCat.mkUnder (CommRingCat.of R) D
  let : IsFinitelyPresentable.{u} B₀ :=
    CommRingCat.isFinitelyPresentable_under (CommRingCat.of R) B₀
      (CategoricalTensor.native_finitePresentation (CommAlgCat.of R B))
  let : IsFinitelyPresentable.{u} D₀ :=
    CommRingCat.isFinitelyPresentable_under (CommRingCat.of R) D₀
      (CategoricalTensor.native_finitePresentation (CommAlgCat.of R D))
  obtain ⟨i, ei, hf, hi⟩ := exists_iso_stage B₀ D₀ F c
    (finiteIntermediateFieldTensorCoconeIsColimit k L R)
    (NativeTensorDescent.isoEquiv R (R ⊗[k] L) B D e)
  let q : (R ⊗[k] i.val.toSubalgebra) →ₐ[R] (R ⊗[k] L) :=
    Algebra.TensorProduct.map (R := k) (S := R) (AlgHom.id R R) i.val.val
  exact ⟨i.val, i.property,
    nativeIsoStage_of_model R (R ⊗[k] i.val.toSubalgebra) (R ⊗[k] L) B D q e ei hf hi⟩

/-- Native isomorphism descent preserves both literal coefficient squares. -/
theorem exists_finiteIntermediateField_tensorProduct_algEquiv
    (k L R B D : Type u) [Field k] [Field L]
    [CommRing R] [CommRing B] [CommRing D]
    [Algebra k L] [Algebra k R] [Algebra.IsAlgebraic k L]
    [Algebra R B] [Algebra R D]
    [Algebra.FinitePresentation R B] [Algebra.FinitePresentation R D]
    (e : ((R ⊗[k] L) ⊗[R] B) ≃ₐ[R ⊗[k] L] ((R ⊗[k] L) ⊗[R] D)) :
    ∃ F : IntermediateField k L, FiniteDimensional k F ∧
      ∃ eF : ((R ⊗[k] F.toSubalgebra) ⊗[R] B) ≃ₐ[R ⊗[k] F.toSubalgebra]
        ((R ⊗[k] F.toSubalgebra) ⊗[R] D),
        (Algebra.TensorProduct.map
            (Algebra.TensorProduct.map (R := k) (S := R) (AlgHom.id R R) F.val)
            (AlgHom.id R D)).comp
              ((AlgEquiv.toAlgHom (R := R ⊗[k] F.toSubalgebra) eF).restrictScalars R) =
          ((AlgEquiv.toAlgHom (R := R ⊗[k] L) e).restrictScalars R).comp
            (Algebra.TensorProduct.map
              (Algebra.TensorProduct.map (R := k) (S := R) (AlgHom.id R R) F.val)
              (AlgHom.id R B)) ∧
        (Algebra.TensorProduct.map
            (Algebra.TensorProduct.map (R := k) (S := R) (AlgHom.id R R) F.val)
            (AlgHom.id R B)).comp
              ((AlgEquiv.toAlgHom (R := R ⊗[k] F.toSubalgebra) eF.symm).restrictScalars R) =
          ((AlgEquiv.toAlgHom (R := R ⊗[k] L) e.symm).restrictScalars R).comp
            (Algebra.TensorProduct.map
              (Algebra.TensorProduct.map (R := k) (S := R) (AlgHom.id R R) F.val)
              (AlgHom.id R D)) :=
  exists_finiteField_isoStage k L R B D e

end EtaleFundamentalGroups

end
