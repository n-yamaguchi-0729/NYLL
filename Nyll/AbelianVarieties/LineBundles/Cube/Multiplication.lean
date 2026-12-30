/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import StacksFrontier.AlgebraicGeometry.Cube.TheoremOfTheCube
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackIsoInvertible
public import Nyll.AlgebraicCurves.Geometry.Curves.IsIntegralSmooth
public import Nyll.SchemeTheory.Modules.Invertible.Field
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor

/-!
# The theorem of the cube for group-valued maps

For three maps into a smooth proper geometrically connected commutative group scheme, this
file proves the tensor identity relating pullbacks of a line bundle along the triple product,
the individual maps, and their pairwise products.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory.CartesianMonoidalCategory

noncomputable section

private theorem pullTensorClass {S T : Scheme.{u}} (a : S ⟶ T) (M N : T.Modules) :
    toSkeleton ((Scheme.Modules.pullback a).obj (M ⊗ N)) =
      toSkeleton ((Scheme.Modules.pullback a).obj M) *
      toSkeleton ((Scheme.Modules.pullback a).obj N) :=
  (toSkeleton_eq_toSkeleton_iff.mpr ⟨pullbackTensorObjIso a M N⟩).trans
    (Skeleton.toSkeleton_tensorObj _ _)

/-- Triviality of the quotient can be checked using the same inverse on every slice. -/
private theorem trivialAfterRestriction {S T : Scheme.{u}} {M N I : T.Modules}
    (inv : N ⊗ I ≅ 𝟙_ T.Modules) (a : S ⟶ T)
    (eq : toSkeleton ((Scheme.Modules.pullback a).obj M) =
      toSkeleton ((Scheme.Modules.pullback a).obj N)) :
    Nonempty ((Scheme.Modules.pullback a).obj (M ⊗ I) ≅ 𝟙_ S.Modules) := by
  apply toSkeleton_eq_toSkeleton_iff.mp
  rw [pullTensorClass, eq, ← pullTensorClass]
  exact toSkeleton_eq_toSkeleton_iff.mpr
    ⟨(Scheme.Modules.pullback a).mapIso inv ≪≫ pullbackTensorUnitObjIso a⟩

section

variable {k : Type u} [Field k] {X : Scheme.{u}} {t : X ⟶ Spec (.of k)}
  [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
  {S T : Over (Spec (.of k))} (L : X.Modules)

private def leg (f : T ⟶ Over.mk t) : T.left.Modules := (Scheme.Modules.pullback f.left).obj L

private def oddTerms (a b c : T ⟶ Over.mk t) : T.left.Modules :=
  leg L (a * b * c) ⊗ leg L a ⊗ leg L b ⊗ leg L c

private def evenTerms (a b c : T ⟶ Over.mk t) : T.left.Modules :=
  leg L (a * b) ⊗ leg L (a * c) ⊗ leg L (b * c)

omit [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)] in
private theorem pullLeg (σ : S ⟶ T) (a : T ⟶ Over.mk t) :
    toSkeleton ((Scheme.Modules.pullback σ.left).obj (leg L a)) = toSkeleton (leg L (σ ≫ a)) :=
  toSkeleton_eq_toSkeleton_iff.mpr ⟨(pullbackComp σ.left a.left).app L⟩

omit [IsCommMonObj (Over.mk t)] in
private theorem evaluateTriple (a b c : T ⟶ Over.mk t) (σ : S ⟶ T) :
    toSkeleton ((Scheme.Modules.pullback σ.left).obj (oddTerms L a b c)) =
    toSkeleton ((Scheme.Modules.pullback σ.left).obj (evenTerms L a b c)) ↔
      toSkeleton (oddTerms L (σ ≫ a) (σ ≫ b) (σ ≫ c)) =
      toSkeleton (evenTerms L (σ ≫ a) (σ ≫ b) (σ ≫ c)) := by
  simp only [oddTerms, evenTerms, pullTensorClass, pullLeg, MonObj.comp_mul,
    Skeleton.toSkeleton_tensorObj]

private theorem identityLeg (line : IsInvertible L) (S : Over (Spec (.of k))) :
    toSkeleton (leg L (1 : S ⟶ Over.mk t)) = 1 := by
  let z := (η : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk t).left
  obtain ⟨e⟩ := IsInvertible.nonempty_iso_tensorUnit_of_field k
    ((Scheme.Modules.pullback z).obj L) (line.pullback z)
  have i : leg L (1 : S ⟶ Over.mk t) ≅ 𝟙_ S.left.Modules :=
    ((pullbackComp S.hom z).app L).symm ≪≫
      (Scheme.Modules.pullback S.hom).mapIso e ≪≫ pullbackTensorUnitObjIso _
  exact (toSkeleton_eq_toSkeleton_iff.mpr ⟨i⟩).trans Skeleton.one_eq.symm

private theorem faceEquality (line : IsInvertible L) (a b c : T ⟶ Over.mk t)
    (face : a = 1 ∨ b = 1 ∨ c = 1) :
    toSkeleton (oddTerms L a b c) = toSkeleton (evenTerms L a b c) := by
  rcases face with rfl | rfl | rfl <;>
    simp only [oddTerms, evenTerms, one_mul, mul_one, Skeleton.toSkeleton_tensorObj,
      identityLeg L line] <;> ac_rfl

end

open Stacks.Groupoids in
/-- Compare the odd and even tensor products first on the universal triple,
then evaluate their isomorphism at the supplied three maps. -/
theorem nonempty_pullback_mul_mul_tensor_iso
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    {Y : Over (Spec (CommRingCat.of k))} (f g h : Y ⟶ Over.mk t) :
    Nonempty (
      (Scheme.Modules.pullback (f * g * h).left).obj L ⊗ (Scheme.Modules.pullback f.left).obj L ⊗
          (Scheme.Modules.pullback g.left).obj L ⊗ (Scheme.Modules.pullback h.left).obj L ≅
        (Scheme.Modules.pullback (f * g).left).obj L ⊗
          (Scheme.Modules.pullback (f * h).left).obj L ⊗
          (Scheme.Modules.pullback (g * h).left).obj L) := by
  let A := Over.mk t
  let V := cubeObj A
  let a := cubeProj₁ A
  let b := cubeProj₂ A
  let c := cubeProj₃ A
  let M := oddTerms L a b c
  let N := evenTerms L a b c
  have m : IsInvertible M :=
    (hL.pullback (a * b * c).left).tensor
      ((hL.pullback a.left).tensor ((hL.pullback b.left).tensor (hL.pullback c.left)))
  have n : IsInvertible N := (hL.pullback (a * b).left).tensor
    ((hL.pullback (a * c).left).tensor (hL.pullback (b * c).left))
  obtain ⟨I, inv, ⟨cancel⟩⟩ := n.exists_tensor_inverse
  have face (σ : A ⊗ A ⟶ V) (hz : σ ≫ a = 1 ∨ σ ≫ b = 1 ∨ σ ≫ c = 1) :
      Nonempty ((Scheme.Modules.pullback σ.left).obj (M ⊗ I) ≅ 𝟙_ _) :=
    trivialAfterRestriction (M := M) cancel σ.left
      ((evaluateTriple L a b c σ).mpr (faceEquality L hL _ _ _ hz))
  have : IsProper A.hom := hpr
  have : IsIntegral A.left := isIntegral_of_smooth_of_geometricallyConnected k t hsm hgc
    (η : 𝟙_ _ ⟶ A).left (Over.w (η : 𝟙_ _ ⟶ A))
  have : IsVariety k A.hom := { toIsIntegral := inferInstance }
  have : IsAbelianVariety k A :=
    .mk (toIsProperVariety := (isProperVariety_iff_isProper k A.hom).mpr hpr)
      (toGeometricallyIntegral := geometricallyIntegral_of_isAlgClosed A.hom)
  have trivial : Nonempty (M ⊗ I ≅ 𝟙_ _) :=
    hasTheoremOfTheCube k A (show V.left.Modules from M ⊗ I)
      (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
        ((isInvertible_iff_tensorInvertible _).mp (m.tensor inv)))
      (face (cubeFace₁ A) (.inl (cubeFace₁_cubeProj₁ A)))
      (face (cubeFace₂ A) (.inr (.inl (cubeFace₂_cubeProj₂ A))))
      (face (cubeFace₃ A) (.inr (.inr (cubeFace₃_cubeProj₃ A))))
  have same : toSkeleton M = toSkeleton N := by
    have left := toSkeleton_eq_toSkeleton_iff.mpr trivial
    have right := toSkeleton_eq_toSkeleton_iff.mpr ⟨cancel⟩
    rw [Skeleton.toSkeleton_tensorObj, ← Skeleton.one_eq] at left right
    calc
      toSkeleton M = toSkeleton M * (toSkeleton N * toSkeleton I) := by rw [right, mul_one]
      _ = (toSkeleton M * toSkeleton I) * toSkeleton N := by ac_rfl
      _ = toSkeleton N := by rw [left, one_mul]
  obtain ⟨iso⟩ := toSkeleton_eq_toSkeleton_iff.mp same
  let σ : Y ⟶ V := lift (lift f g) h
  have eq := (evaluateTriple L a b c σ).mp (toSkeleton_eq_toSkeleton_iff.mpr
    ⟨(Scheme.Modules.pullback σ.left).mapIso iso⟩)
  simp only [σ, a, b, c, cubeProj₁, cubeProj₂, cubeProj₃,
    lift_fst_assoc] at eq
  erw [lift_fst, lift_snd, lift_snd] at eq
  exact toSkeleton_eq_toSkeleton_iff.mp eq

end

end AlgebraicGeometry.Scheme.Modules
