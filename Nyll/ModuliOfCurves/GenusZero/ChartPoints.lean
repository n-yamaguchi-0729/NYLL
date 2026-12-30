/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.GenusZero.Normalized
public import Nyll.ModuliOfCurves.GenusZero.Naturality

/-!
# Rational points of the normalized chart

We compare the projective orbit calculation with the points of the
relative configuration scheme over a fixed base. The comparison commutes
with field extension and with retaining any subset of the extra labels.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.GenusZero

open CategoryTheory AlgebraicGeometry

universe u u' v w

variable {ι : Type v} {R : Type u} {R' : Type u'} [CommRing R] [CommRing R']

/-- Invertible differences remain invertible under every ring homomorphism. -/
def mapAdmissible (σ : R →+* R') (x : Admissible R ι) : Admissible R' ι :=
  ⟨σ ∘ x.val, fun i => ⟨(x.property.1 i).1.map σ, by
    rw [Function.comp_apply, ← map_one σ, ← map_sub]
    exact (x.property.1 i).2.map σ⟩, by
    intro i j h
    rw [Function.comp_apply, Function.comp_apply, ← map_sub]
    exact (x.property.2 h).map σ⟩

/-- Transport the coordinates through an identification of coefficient rings. -/
def admissibleCongr (e : R ≃+* R') (ι : Type v) : Admissible R ι ≃ Admissible R' ι where
  toFun := mapAdmissible e.toRingHom
  invFun := mapAdmissible e.symm.toRingHom
  left_inv x := Subtype.ext (funext fun i => e.symm_apply_apply (x.val i))
  right_inv x := Subtype.ext (funext fun i => e.apply_symm_apply (x.val i))

variable {S : Scheme.{u}}

/-- The literal coordinates of the chart on affine test schemes. -/
def affinePoints (s : Spec (.of R) ⟶ S) (ι : Type v) [Finite ι] :
    (Over.mk s ⟶ normalized S ι) ≃ Admissible R ι :=
  (normalizedEquiv (Over.mk s) ι).trans
    (admissibleCongr (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv ι)

theorem affinePoints_val (s : Spec (.of R) ⟶ S) [Finite ι]
    (x : Over.mk s ⟶ normalized S ι) (i : ι) :
    (affinePoints s ι x).val i =
      (Scheme.ΓSpecIso (.of R)).hom ((normalizedEquiv (Over.mk s) ι x).val i) := rfl

theorem affinePoints_natural {A : Type u} [CommRing A] (σ : R →+* A)
    (s : Spec (.of R) ⟶ S) [Finite ι] (x : Over.mk s ⟶ normalized S ι) :
    affinePoints (Spec.map (CommRingCat.ofHom σ) ≫ s) ι
      (Over.homMk (V := Over.mk s) (Spec.map (CommRingCat.ofHom σ)) rfl ≫ x) =
      mapAdmissible σ (affinePoints s ι x) := by
  apply Subtype.ext
  funext i
  rw [affinePoints_val, normalizedEquiv_natural]
  change (Scheme.ΓSpecIso (.of A)).hom
    ((Spec.map (CommRingCat.ofHom σ)).appTop _) = _
  rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
  rfl

variable {K L : Type u} [Field K] [Field L]

/-- Over a field the conditions on coordinates say exactly that they form an
embedding into the affine line with zero and one removed. -/
def admissibleField (K : Type u) [Field K] (ι : Type v) :
    Admissible K ι ≃ Parameters K ι where
  toFun a := ⟨fun i => ⟨a.val i, (a.property.1 i).1.ne_zero,
    sub_ne_zero.mp (a.property.1 i).2.ne_zero⟩, by
      intro i j h
      by_contra hne
      exact sub_ne_zero.mp (a.property.2 hne).ne_zero (congrArg Subtype.val h)⟩
  invFun z := ⟨fun i => (z i).val, fun i =>
    ⟨isUnit_iff_ne_zero.mpr (z i).property.1,
      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (z i).property.2)⟩,
      fun _ _ h => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun e =>
        h (z.injective (Subtype.ext e)))⟩
  left_inv _ := rfl
  right_inv z := Function.Embedding.ext fun _ => rfl

variable [Finite ι] (s : Spec (.of K) ⟶ S)

/-- The point corresponding to a projective orbit is determined by the cross ratios. -/
def chartPoint (s : Spec (.of K) ⟶ S) (ι : Type v) [Finite ι] :
    Quotient (projectiveSetoid K ι) ≃ (Over.mk s ⟶ normalized S ι) :=
  (classification K ι).trans ((admissibleField K ι).symm.trans (affinePoints s ι).symm)

theorem chartPoint_coord (q : Quotient (projectiveSetoid K ι)) (i : ι) :
    (affinePoints s ι (chartPoint s ι q)).val i = (classification K ι q i).val := by
  unfold chartPoint
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem chartPoint_baseChange (σ : K →+* L) (q : Quotient (projectiveSetoid K ι)) :
    chartPoint (Spec.map (CommRingCat.ofHom σ) ≫ s) ι (baseChange σ q) =
      Over.homMk (V := Over.mk s) (Spec.map (CommRingCat.ofHom σ)) rfl ≫ chartPoint s ι q := by
  apply (affinePoints _ ι).injective
  rw [affinePoints_natural]
  apply Subtype.ext
  funext i
  rw [chartPoint_coord, classification_baseChange]
  change σ _ = σ ((affinePoints s ι (chartPoint s ι q)).val i)
  rw [chartPoint_coord]

theorem chartPoint_restrict {κ : Type w} [Finite κ] (e : κ ↪ ι)
    (q : Quotient (projectiveSetoid K ι)) :
    chartPoint s κ (restrict ((Function.Embedding.refl (Fin 3)).sumMap e) q) =
      chartPoint s ι q ≫ Configuration.restrict (parameterLine S) e := by
  apply (affinePoints s κ).injective
  apply Subtype.ext
  funext i
  rw [chartPoint_coord, classification_restrict, affinePoints_val, normalizedEquiv_restrict]
  exact (chartPoint_coord s q (e i)).symm

end Nyll.ModuliOfCurves.GenusZero
