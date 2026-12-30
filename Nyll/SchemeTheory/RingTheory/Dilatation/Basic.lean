/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import StacksFrontier.RingTheory.Blowup.Basic
public import StacksFrontier.RingTheory.Blowup.Defs

import Mathlib.Algebra.Algebra.Bilinear
import StacksFrontier.RingTheory.Blowup.IdealFactorization

/-! # Affine dilatation algebras -/

@[expose] public section

noncomputable section

namespace AffineDilatation

universe u

variable {A : Type u} [CommRing A]

/-- The generators of the affine blowup algebra in the localization away from `a`. -/
def gen (I : Ideal A) (a : A) : Set (Localization.Away a) :=
  affineBlowupGenSet I a

/-- The affine dilatation algebra in the localization away from `a`. -/
def subalgebra (I : Ideal A) (a : A) : Subalgebra A (Localization.Away a) :=
  affineBlowupAlgebra I a (Localization.Away a)

/-- The underlying ring of the affine dilatation algebra. -/
abbrev Ring (I : Ideal A) (a : A) : Type u :=
  ↥(subalgebra I a)

/-- The canonical fraction attached to an element of the defining ideal. -/
def divElem (I : Ideal A) (a : A) (g : A) (hg : g ∈ I) : Ring I a :=
  affineBlowupFraction I a (Localization.Away a) hg

@[simp]
theorem coe_divElem (I : Ideal A) (a : A) (g : A) (hg : g ∈ I) :
    ((divElem I a g hg : Ring I a) : Localization.Away a) =
      IsLocalization.mk' (Localization.Away a) g
        (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a) :=
  rfl

theorem coe_algebraMap (I : Ideal A) (a : A) (g : A) :
    ((algebraMap A (Ring I a) g : Ring I a) : Localization.Away a) =
      algebraMap A (Localization.Away a) g :=
  rfl

theorem algebraMap_mul_divElem (I : Ideal A) (a : A) (g : A) (hg : g ∈ I) :
    algebraMap A (Ring I a) a * divElem I a g hg = algebraMap A (Ring I a) g :=
  algebraMap_mul_affineBlowupFraction I a (Localization.Away a) hg

theorem mem_gen_iff (I : Ideal A) (a : A) (x : Localization.Away a) :
    x ∈ gen I a ↔ ∃ g ∈ I, IsLocalization.mk' (Localization.Away a) g
      (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a) = x := by
  unfold gen affineBlowupGenSet
  rw [Localization.mk_eq_mk']
  rfl

theorem subalgebra_eq_adjoin (I : Ideal A) (a : A) :
    subalgebra I a = Algebra.adjoin A (gen I a) := by
  unfold subalgebra affineBlowupAlgebra
  congr 1
  ext x
  rw [mem_gen_iff]
  exact ⟨fun ⟨g, hg, he⟩ ↦ ⟨g, hg, he.symm⟩, fun ⟨g, hg, he⟩ ↦ ⟨g, hg, he.symm⟩⟩

theorem gen_subset (I : Ideal A) (a : A) :
    gen I a ⊆ (subalgebra I a : Set (Localization.Away a)) := by
  rw [subalgebra_eq_adjoin]
  exact Algebra.subset_adjoin

theorem divElem_mem (I : Ideal A) (a : A) (g : A) (hg : g ∈ I) :
    ((divElem I a g hg : Ring I a) : Localization.Away a) ∈ gen I a :=
  (mem_gen_iff I a _).mpr ⟨g, hg, rfl⟩

end AffineDilatation

namespace AbelianVarieties.NOSProofs.AffineDilatationRegularity.AffineDilatation.BasicProps

open _root_.AffineDilatation

theorem isSMulRegular {A : Type*} [CommRing A] (I : Ideal A) (a : A) :
    IsSMulRegular (Ring I a) a := by
  have hreg : IsSMulRegular (Localization.Away a) a :=
    IsSMulRegular.of_map (algebraMap A (Localization.Away a))
      (fun x ↦ (Algebra.smul_def a x).symm)
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).isSMulRegular _)
  exact fun _ _ h ↦ Subtype.ext (hreg (congrArg Subtype.val h))

end AbelianVarieties.NOSProofs.AffineDilatationRegularity.AffineDilatation.BasicProps

namespace AffineDilatation

theorem isSMulRegular_and_map_eq_span_singleton
    {A : Type*} [CommRing A] (I : Ideal A) (a : A) (ha : a ∈ I) :
    IsSMulRegular (Ring I a) a ∧
      I.map (algebraMap A (Ring I a)) = Ideal.span {algebraMap A (Ring I a) a} :=
  ⟨AbelianVarieties.NOSProofs.AffineDilatationRegularity.AffineDilatation.BasicProps.isSMulRegular
      I a,
    affineBlowupAlgebra.map_ideal_eq_span_singleton I a ha⟩

theorem finiteType_of_fg
    {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (I : Ideal A) (a : A) (hI : I.FG) :
    Algebra.FiniteType R (Ring I a) := by
  classical
  let L := Localization.Away a
  let f : A →ₗ[A] L :=
    (Algebra.lmul A L (IsLocalization.Away.invSelf (S := L) a)).comp (Algebra.linearMap A L)
  have hgen : gen I a = f '' (I : Set A) := by
    unfold gen affineBlowupGenSet
    apply Set.image_congr
    intro x _
    change Localization.mk x _ = IsLocalization.Away.invSelf (S := L) a * algebraMap A L x
    rw [Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
    rfl
  obtain ⟨s, hs⟩ := hI
  have hs' : Submodule.span A (s : Set A) = (I : Submodule A A) := hs
  have hfg : (subalgebra I a).FG := by
    refine ⟨s.image f, ?_⟩
    calc
      Algebra.adjoin A (↑(s.image f) : Set L) =
          Algebra.adjoin A (Submodule.span A (f '' (s : Set A)) : Set L) := by
        rw [Finset.coe_image, Algebra.adjoin_span]
      _ = Algebra.adjoin A (f '' (I : Set A)) := by
        rw [Submodule.span_image, hs', Submodule.map_coe]
      _ = subalgebra I a := by rw [← hgen, subalgebra_eq_adjoin]
  exact Algebra.FiniteType.trans (S := A) inferInstance ((Subalgebra.fg_iff_finiteType _).mp hfg)

theorem mem_subalgebra_iff_exists_mem_pow
    {A : Type*} [CommRing A] (I : Ideal A) (a : A) (ha : a ∈ I) (x : Localization.Away a) :
    x ∈ subalgebra I a ↔
      ∃ (n : ℕ) (g : A), g ∈ I ^ n ∧
        IsLocalization.mk' (Localization.Away a) g (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) = x := by
  rw [subalgebra_eq_adjoin]
  change x ∈ affineBlowup I a ↔ _
  rw [affineBlowup_mem_iff I a ha, Localization.mk_eq_mk']
  constructor
  · rintro ⟨n, g, hg, he⟩
    exact ⟨n, g, hg, he.symm⟩
  · rintro ⟨n, g, hg, he⟩
    exact ⟨n, g, hg, he.symm⟩

end AffineDilatation
