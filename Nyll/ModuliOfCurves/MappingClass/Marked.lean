/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Pure mapping classes of a marked space

On a connected closed orientable surface the identity action on integral
second homology characterizes orientation preservation. We fix each marked
point throughout the isotopy. The orientation and the quotient are defined
without choosing local coordinates or a fundamental class.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.MappingClass

open CategoryTheory AlgebraicTopology
open scoped unitInterval

universe u v

/-- Integral second singular homology. -/
def secondHomology : TopCat.{u} ⥤ AddCommGrpCat.{u} :=
  (singularHomologyFunctor AddCommGrpCat.{u} 2).obj (AddCommGrpCat.of (ULift.{u} ℤ))

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- The morphism in `TopCat` induced by a homeomorphism. -/
def asMap (f : X ≃ₜ X) : TopCat.of X ⟶ TopCat.of X :=
  (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of X) f).hom

private theorem asMap_one : asMap (1 : X ≃ₜ X) = 𝟙 _ := by
  ext
  rfl

private theorem asMap_mul (f g : X ≃ₜ X) : asMap (f * g) = asMap g ≫ asMap f := by
  ext
  rfl

/-- Homeomorphisms preserving orientation on a closed oriented surface
and fixing the ordered markings pointwise. -/
def marked (m : ι ↪ X) : Subgroup (X ≃ₜ X) where
  carrier := {f | secondHomology.map (asMap f) = 𝟙 _ ∧ ∀ i, f (m i) = m i}
  one_mem' := ⟨by rw [asMap_one, secondHomology.map_id], fun _ => rfl⟩
  mul_mem' {f g} hf hg :=
    ⟨by rw [asMap_mul, Functor.map_comp, hf.1, hg.1, Category.id_comp],
      fun i => by rw [Homeomorph.mul_apply, hg.2 i, hf.2 i]⟩
  inv_mem' {f} hf := by
    have h := congrArg (fun j : X ≃ₜ X => secondHomology.map (asMap j)) (inv_mul_cancel f)
    change secondHomology.map (asMap (f⁻¹ * f)) = secondHomology.map (asMap 1) at h
    rw [asMap_mul, Functor.map_comp, hf.1, Category.id_comp, asMap_one, secondHomology.map_id] at h
    exact ⟨h, fun i => f.injective (by rw [Homeomorph.inv_apply, f.apply_symm_apply, hf.2 i])⟩

variable (m : ι ↪ X)

/-- An isotopy consists of a jointly continuous family and its jointly
continuous family of inverses. Each time slice has to fix the labels. -/
structure Isotopy (a b : marked m) where
  /-- Homeomorphism at time `t`. -/
  slice : I → marked m
  /-- The family starts at `a`. -/
  source : slice 0 = a
  /-- The family ends at `b`. -/
  target : slice 1 = b
  /-- Evaluation is jointly continuous. -/
  continuous : Continuous (fun p : I × X => (slice p.1).val p.2)
  /-- Inverse evaluation is jointly continuous. -/
  continuous_inv : Continuous (fun p : I × X => (slice p.1).val.symm p.2)

variable {m} {a b c d : marked m}

/-- The constant isotopy. -/
def Isotopy.refl (a : marked m) : Isotopy m a a where
  slice _ := a
  source := rfl
  target := rfl
  continuous := a.val.continuous.comp continuous_snd
  continuous_inv := a.val.symm.continuous.comp continuous_snd

/-- Pointwise composition of isotopies. -/
def Isotopy.mul (P : Isotopy m a b) (Q : Isotopy m c d) : Isotopy m (a * c) (b * d) where
  slice t := P.slice t * Q.slice t
  source := by rw [P.source, Q.source]
  target := by rw [P.target, Q.target]
  continuous := P.continuous.comp (continuous_fst.prodMk Q.continuous)
  continuous_inv := Q.continuous_inv.comp (continuous_fst.prodMk P.continuous_inv)

/-- Pointwise inversion of an isotopy. -/
def Isotopy.inv (P : Isotopy m a b) : Isotopy m a⁻¹ b⁻¹ where
  slice t := (P.slice t)⁻¹
  source := by rw [P.source]
  target := by rw [P.target]
  continuous := P.continuous_inv
  continuous_inv := P.continuous

variable (m)

/-- Marked homeomorphisms isotopic to the identity relative to the labels. -/
def trivial : Subgroup (marked m) where
  carrier := {f | Nonempty (Isotopy m 1 f)}
  one_mem' := ⟨Isotopy.refl _⟩
  mul_mem' := by
    rintro a b ⟨p⟩ ⟨q⟩
    have r := p.mul q
    rw [one_mul] at r
    exact ⟨r⟩
  inv_mem' := by
    rintro a ⟨p⟩
    have q := p.inv
    rw [inv_one] at q
    exact ⟨q⟩

instance : (trivial m).Normal where
  conj_mem := by
    rintro n ⟨p⟩ g
    have q := ((Isotopy.refl g).mul p).mul (Isotopy.refl g⁻¹)
    rw [mul_one, mul_inv_cancel] at q
    exact ⟨q⟩

/-- Pure orientation-preserving mapping class group of a marked closed
oriented surface. We use the discrete topology for profinite completion. -/
def Pure := marked m ⧸ trivial m

instance : Group (Pure m) := inferInstanceAs (Group (marked m ⧸ trivial m))
instance : TopologicalSpace (Pure m) := ⊥
instance : DiscreteTopology (Pure m) := ⟨rfl⟩

/-- The class of an orientation-preserving marked homeomorphism. -/
def toPure : marked m →* Pure m := QuotientGroup.mk' (trivial m)

theorem toPure_surjective : Function.Surjective (toPure m) :=
  QuotientGroup.mk'_surjective _

theorem toPure_eq_iff (a b : marked m) :
    toPure m a = toPure m b ↔ Nonempty (Isotopy m a b) := by
  change QuotientGroup.mk a = (QuotientGroup.mk b : marked m ⧸ trivial m) ↔ _
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨p⟩
    have q := (Isotopy.refl a).mul p
    rw [mul_one, mul_inv_cancel_left] at q
    exact ⟨q⟩
  · rintro ⟨p⟩
    have q := (Isotopy.refl a⁻¹).mul p
    rw [inv_mul_cancel] at q
    exact ⟨q⟩

end Nyll.ModuliOfCurves.MappingClass
