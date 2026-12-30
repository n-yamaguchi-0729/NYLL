/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.FiniteFamilyModel
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
import StacksFrontier.AlgebraicGeometry.Picard.FrobeniusTorsion
import StacksFrontier.AlgebraicGeometry.Etale.TopologicalProperties.RelativeFrobenius

/-!
# Pure Inseparable Affine

Stacks supplies the field power descent and the étale relative Frobenius
isomorphism (Tag 0EBS). Pasting the latter gives the result for every iterate.
In characteristic zero the exponential characteristic is one.
-/

@[expose] public section

noncomputable section
open CategoryTheory Limits AlgebraicGeometry
universe u
namespace EtaleFundamentalGroups

section

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
variable [IsPurelyInseparable k L] [FiniteDimensional k L]
variable (p : ℕ) [ExpChar k p] [ExpChar L p]

omit [ExpChar L p] in
/-- A single Frobenius power sends every element of a finite purely inseparable
extension into the original field. -/
theorem exists_uniform_purelyInseparable_exponent :
    ∃ n : ℕ, ∀ x : L, x ^ p ^ n ∈ (algebraMap k L).range :=
  ⟨IsPurelyInseparable.exponent k L, fun x ↦ IsPurelyInseparable.exponent_def' k p x⟩

/-- The Frobenius power factors in both directions through the original field. -/
theorem exists_purelyInseparable_frobenius_factorization :
    ∃ (n : ℕ) (σ : L →+* k),
      (algebraMap k L).comp σ = iterateFrobenius L p n ∧
        σ.comp (algebraMap k L) = iterateFrobenius k p n := by
  obtain ⟨n, hn⟩ := exists_uniform_purelyInseparable_exponent k L p
  exact ⟨n, Stacks.FieldTheory.powDescent k L p n hn,
    RingHom.ext (Stacks.FieldTheory.algebraMap_powDescent hn),
    RingHom.ext (Stacks.FieldTheory.powDescent_algebraMap hn)⟩

end

open Stacks.Frobenius

variable (k : Type u) [Field k] (p n : ℕ) [ExpChar k p]

/-- The Frobenius power on every algebra, including the zero algebra. -/
def algebraFrobeniusPower (R : Type u) [CommRing R] [Algebra k R] : R →+* R := by
  classical
  by_cases h : Nontrivial R
  · let : ExpChar R p := expChar_of_injective_algebraMap (algebraMap k R).injective p
    exact iterateFrobenius R p n
  · exact RingHom.id R

theorem algebraFrobeniusPower_apply (R : Type u) [CommRing R] [Algebra k R] (x : R) :
    algebraFrobeniusPower k p n R x = x ^ p ^ n := by
  classical
  unfold algebraFrobeniusPower
  split_ifs with h
  · rfl
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp h
    exact Subsingleton.elim _ _

theorem algebraFrobeniusPower_naturality
    (R B : Type u) [CommRing R] [Algebra k R] [CommRing B] [Algebra k B] (f : R →+* B) :
    f.comp (algebraFrobeniusPower k p n R) =
      (algebraFrobeniusPower k p n B).comp f := by
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, algebraFrobeniusPower_apply, map_pow]

/-- The algebra structure on global sections induced by the specified map to the field spectrum. -/
abbrev affineCoordinateAlgebra (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) :
    Algebra k Γ(X, ⊤) :=
  (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra

/-- Frobenius power on an affine scheme over a field. -/
def affineSchemeFrobeniusPower (X : Scheme.{u}) [IsAffine X]
    (f : X ⟶ Spec (.of k)) : X ⟶ X :=
  letI : Algebra k Γ(X, ⊤) := affineCoordinateAlgebra k X f
  X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
    (algebraFrobeniusPower k p n Γ(X, ⊤))) ≫ X.isoSpec.inv

theorem affineSchemeFrobeniusPower_naturality
    (X Y : Scheme.{u}) [IsAffine X] [IsAffine Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) (a : X ⟶ Y) :
    a ≫ affineSchemeFrobeniusPower k p n Y g =
      affineSchemeFrobeniusPower k p n X f ≫ a := by
  let : Algebra k Γ(X, ⊤) := affineCoordinateAlgebra k X f
  let : Algebra k Γ(Y, ⊤) := affineCoordinateAlgebra k Y g
  have hw : Spec.map (a.appTop) ≫
      Spec.map (CommRingCat.ofHom (algebraFrobeniusPower k p n Γ(Y, ⊤))) =
    Spec.map (CommRingCat.ofHom (algebraFrobeniusPower k p n Γ(X, ⊤))) ≫
      Spec.map (a.appTop) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact algebraFrobeniusPower_naturality k p n Γ(Y, ⊤) Γ(X, ⊤) a.appTop.hom
  dsimp only [affineSchemeFrobeniusPower]
  rw [← Scheme.isoSpec_hom_naturality_assoc, reassoc_of% hw,
    Scheme.isoSpec_inv_naturality]
  simp only [Category.assoc]

private theorem affineSchemeFrobeniusPower_eq_absolute [Fact p.Prime]
    (X : Scheme.{u}) [IsAffine X] (f : X ⟶ Spec (.of k)) (hX : IsInCharacteristic X p) :
    affineSchemeFrobeniusPower k p n X f = absoluteFrobeniusPow X p hX n := by
  let : Algebra k Γ(X, ⊤) := affineCoordinateAlgebra k X f
  have hR := isInCharacteristic_of_hom X.isoSpec.inv p hX
  dsimp only [affineSchemeFrobeniusPower]
  erw [specMap_eq_absoluteFrobeniusPow (algebraFrobeniusPower k p n Γ(X, ⊤)) p n hR
      (algebraFrobeniusPower_apply k p n Γ(X, ⊤)),
    absoluteFrobeniusPow_naturality X.isoSpec.inv p hR hX n, Iso.hom_inv_id_assoc]

private theorem affineSchemeFrobeniusPower_one [ExpChar k 1]
    (X : Scheme.{u}) [IsAffine X] (f : X ⟶ Spec (.of k)) :
    affineSchemeFrobeniusPower k 1 n X f = 𝟙 X := by
  let : Algebra k Γ(X, ⊤) := affineCoordinateAlgebra k X f
  have h : CommRingCat.ofHom (algebraFrobeniusPower k 1 n Γ(X, ⊤)) = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change algebraFrobeniusPower k 1 n Γ(X, ⊤) x = x
    rw [algebraFrobeniusPower_apply, one_pow, pow_one]
  dsimp only [affineSchemeFrobeniusPower]
  erw [h, Spec.map_id, Category.id_comp, Iso.hom_inv_id]

private theorem absolutePower_isPullback [Fact p.Prime] {X Y : Scheme.{u}}
    (a : X ⟶ Y) [Etale a] (hY : IsInCharacteristic Y p) :
    IsPullback (absoluteFrobeniusPow X p (isInCharacteristic_of_hom a p hY) n)
      a a (absoluteFrobeniusPow Y p hY n) := by
  induction n with
  | zero =>
    rw [absoluteFrobeniusPow_zero, absoluteFrobeniusPow_zero]
    exact IsPullback.id_horiz a
  | succ n ih =>
    rw [absoluteFrobeniusPow_succ_eq_comp, absoluteFrobeniusPow_succ_eq_comp]
    refine IsPullback.paste_horiz ?_ ih
    let U := Over.mk a
    let : Etale U.hom := inferInstanceAs (Etale a)
    let e := (Over.forget Y).mapIso (asIso (relativeFrobenius Y p hY U))
    exact IsPullback.of_iso_pullback ⟨absoluteFrobenius_naturality a p _ hY⟩ e
      (relativeFrobenius_fst Y p hY U) (relativeFrobenius_snd Y p hY U)

/-- Relative Frobenius, with the actual scheme pullback as its target. -/
def affineSchemeRelativeFrobenius
    (X Y : Scheme.{u}) [IsAffine X] [IsAffine Y]
    (g : Y ⟶ Spec (.of k)) (a : X ⟶ Y) :
    X ⟶ pullback (affineSchemeFrobeniusPower k p n Y g) a :=
  pullback.lift a (affineSchemeFrobeniusPower k p n X (a ≫ g))
    (affineSchemeFrobeniusPower_naturality k p n X Y (a ≫ g) g a)

/-- Relative Frobenius on affine étale schemes is invertible, including empty schemes. -/
theorem affineSchemeRelativeFrobenius_isIso
    (X Y : Scheme.{u}) [IsAffine X] [IsAffine Y]
    (g : Y ⟶ Spec (.of k)) (a : X ⟶ Y) [Etale a] :
    IsIso (affineSchemeRelativeFrobenius k p n X Y g a) := by
  have hcart : IsPullback (affineSchemeFrobeniusPower k p n X (a ≫ g)) a a
      (affineSchemeFrobeniusPower k p n Y g) := by
    rcases expChar_is_prime_or_one k p with hp | rfl
    · let : Fact p.Prime := ⟨hp⟩
      let : CharP k p := (expChar_prime_iff k hp).mp inferInstance
      have hY := isInCharacteristic_of_hom g p
        (isInCharacteristic_spec k p (CharP.cast_eq_zero k p))
      rw [affineSchemeFrobeniusPower_eq_absolute k p n X _ (isInCharacteristic_of_hom a p hY),
        affineSchemeFrobeniusPower_eq_absolute k p n Y _ hY]
      exact absolutePower_isPullback p n a hY
    · rw [affineSchemeFrobeniusPower_one, affineSchemeFrobeniusPower_one]
      exact IsPullback.id_horiz a
  have heq : affineSchemeRelativeFrobenius k p n X Y g a = hcart.flip.isoPullback.hom := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans hcart.flip.isoPullback_hom_fst.symm
    · exact (pullback.lift_snd _ _ _).trans hcart.flip.isoPullback_hom_snd.symm
  rw [heq]
  infer_instance

/-- Pullback by Frobenius recovers each actual finite étale cover of an affine scheme. -/
def affineFrobeniusPullbackObjIso
    (X : Scheme.{u}) [IsAffine X] (f : X ⟶ Spec (.of k))
    (Z : AlgebraicGeometry.FiniteEtale X) :
    Z ≅ (AlgebraicGeometry.FiniteEtale.pullback
      (affineSchemeFrobeniusPower k p n X f)).obj Z := by
  let a : Z.left ⟶ X := Z.hom
  let : IsAffine Z.left := isAffine_of_isAffineHom a
  let q := affineSchemeRelativeFrobenius k p n Z.left X f Z.hom
  let : IsIso q := affineSchemeRelativeFrobenius_isIso k p n Z.left X f Z.hom
  refine MorphismProperty.Over.isoMk
    (asIso q ≪≫ pullbackSymmetry (affineSchemeFrobeniusPower k p n X f) Z.hom) ?_
  change (q ≫ (pullbackSymmetry _ _).hom) ≫ pullback.snd Z.hom _ = Z.hom
  rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
  exact pullback.lift_fst _ _ _

end EtaleFundamentalGroups
