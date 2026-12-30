/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AbelianVarieties.LineBundles.Cube.Multiplication
public import Nyll.SchemeTheory.Modules.Invertible.Field

/-!
# A tensor relation between translates of a line bundle

On a smooth proper geometrically connected commutative group scheme over an algebraically
closed field, the tensor product of the translates of a line bundle by two rational points
is isomorphic to the translate by their product tensored with the original line bundle.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory.CartesianMonoidalCategory

/-- Evaluate the theorem of the cube at the identity and two constant maps.
A line over the field is trivial, so the three constant factors cancel. -/
theorem forall_nonempty_pullback_translate_tensor_iso
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t) :
    Nonempty (
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (toUnit (Over.mk t) ≫ x)).left).obj L ⊗
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (toUnit (Over.mk t) ≫ y)).left).obj L ≅
      (Scheme.Modules.pullback (𝟙 (Over.mk t) * (toUnit (Over.mk t) ≫ (x * y))).left).obj L ⊗
      L) := by
  let A := Over.mk t
  let P := fun g : A ⟶ A => (Scheme.Modules.pullback g.left).obj L
  let c := fun z : 𝟙_ (Over (Spec (.of k))) ⟶ A => toUnit A ≫ z
  have trivial (z : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
      Nonempty (P (c z) ≅ 𝟙_ X.Modules) := by
    obtain ⟨fibre⟩ := IsInvertible.nonempty_iso_tensorUnit_of_field k
      ((Scheme.Modules.pullback z.left).obj L) (hL.pullback z.left)
    let p := (toUnit A).left
    exact ⟨((Scheme.Modules.pullbackComp p z.left).app L).symm ≪≫
      (Scheme.Modules.pullback p).mapIso fibre ≪≫ Scheme.Modules.pullbackTensorUnitObjIso p⟩
  obtain ⟨ex⟩ := trivial x
  obtain ⟨ey⟩ := trivial y
  obtain ⟨exy⟩ := trivial (x * y)
  have cube := nonempty_pullback_mul_mul_tensor_iso k t hsm hpr hgc L hL
    (𝟙 A) (toUnit A ≫ x) (toUnit A ≫ y)
  rw [mul_assoc (𝟙 A), ← MonObj.comp_mul] at cube
  obtain ⟨e⟩ := cube
  let pair : P (c x) ⊗ P (c y) ≅ 𝟙_ X.Modules := tensorIso ex ey ≪≫ ρ_ _
  let origin : P (𝟙 A) ⊗ (P (c x) ⊗ P (c y)) ≅ L :=
    tensorIso ((Scheme.Modules.pullbackId X).app L) pair ≪≫ ρ_ _
  exact ⟨(Iso.refl _ ⊗ᵢ ((ρ_ _).symm ≪≫ (Iso.refl _ ⊗ᵢ exy.symm))) ≪≫
    e.symm ≪≫ (Iso.refl _ ⊗ᵢ origin)⟩

end AlgebraicGeometry.Scheme.Modules
