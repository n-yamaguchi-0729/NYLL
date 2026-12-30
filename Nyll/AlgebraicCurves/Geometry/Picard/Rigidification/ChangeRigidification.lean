/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.TensorInverseIso
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Modules.Invertible.Field
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual

public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.UnrigidifiedAlgEquivZero

/-! # Normalising the underlying line bundle at a new section -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.RelPicard.ChangeRigidification

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}

/-- The actual base-change map commutes with the second projection. -/
theorem baseChangeSnd_snd {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) : baseChangeSnd c ψ ≫ pullback.snd c t = pullback.snd c t' ≫ ψ.val :=
  baseChangeSnd_over_test c ψ

variable (ε₁ ε₂ : SchemeHomOver (𝟙 (Spec (.of R))) c)

/-- The dual of the restriction supplies the correcting line on the base. -/
noncomputable def qinv {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    (M : RigidifiedLineBundle c ε₁ t) : T.Modules :=
  rigCorrection ε₂ t M.L

theorem qinv_isInvertible {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    (M : RigidifiedLineBundle c ε₁ t) : Scheme.Modules.IsInvertible (qinv ε₁ ε₂ M) :=
  (M.isInvertible.pullback (rigSection c t ε₂)).dual.1

/-- Forget the first marking before normalising at the second one. -/
noncomputable def twist {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    (M : RigidifiedLineBundle c ε₁ t) : RigidifiedLineBundle c ε₂ t :=
  RigidifiedLineBundle.ofInvertible M.L M.isInvertible

/-- The underlying module is the original bundle tensored with the chosen base inverse. -/
theorem twist_L {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (M : RigidifiedLineBundle c ε₁ t)
    :
    (twist ε₁ ε₂ M).L = M.L ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj (qinv ε₁ ε₂ M) :=
  RigidifiedLineBundle.ofInvertible_L_eq_tensor (ε := ε₂) M.L M.isInvertible

/-- Compare the chosen twist with a specified inverse evaluation. -/
def twistIsoOfInverse {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (M : RigidifiedLineBundle c ε₁ t)
    (Q : T.Modules) (hQ : (Scheme.Modules.pullback (rigSection c t ε₂)).obj M.L ⊗ Q ≅ 𝟙_ _) :
    (twist ε₁ ε₂ M).L ≅ M.L ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj Q :=
  let d := (M.isInvertible.pullback (rigSection c t ε₂)).dual.2.some
  let i := tensorInverseIsoOfIso (Iso.refl _) d hQ
  (tensorLeft M.L).mapIso ((Scheme.Modules.pullback (pullback.snd c t)).mapIso i)

/-- Isomorphic input line bundles have isomorphic twists. -/
theorem twist_congr {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M M' : RigidifiedLineBundle c ε₁ t)
    (e : Nonempty (M.L ≅ M'.L)) : Nonempty ((twist ε₁ ε₂ M).L ≅ (twist ε₁ ε₂ M').L) :=
  e.map (Scheme.Modules.rigidifyMapIso (rigSection c t ε₂) (pullback.snd c t))

/-- Changing rigidification commutes with the actual test-scheme pullback. -/
theorem twist_natural {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) (M : RigidifiedLineBundle c ε₁ t) :
    Nonempty (((twist ε₁ ε₂ M).pullbackAlong ψ).L ≅ (twist ε₁ ε₂ (M.pullbackAlong ψ)).L) :=
  RigidifiedLineBundle.nonempty_ofInvertible_pullbackAlong_iso (ε := ε₂) ψ M.isInvertible

/-- Changing rigidification preserves fibrewise algebraic equivalence to zero. -/
theorem twist_cut {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M : RigidifiedLineBundle c ε₁ t)
    (hM : FibrewiseAlgEquivZero M) : FibrewiseAlgEquivZero (twist ε₁ ε₂ M) := by
  let x : Unrigidified.Classes c t := Quot.mk _ ⟨M.L, M.isInvertible⟩
  exact (Unrigidified.normalize_zero_iff ε₂ t x).mp hM

end AlgebraicGeometry.RelPicard.ChangeRigidification
