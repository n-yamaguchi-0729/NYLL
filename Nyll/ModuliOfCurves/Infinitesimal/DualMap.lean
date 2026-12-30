/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Variety.Tangent.Defs
public import StacksFrontier.Algebra.TrivSqZeroExtKernel
public import StacksFrontier.AlgebraicGeometry.Smooth.FormallySmoothScheme

/-!
# The dual number construction on affine tests

For each homomorphism `R → A` we need both its coefficientwise extension
and the specialization `A[ε] → A` attached to a given `R[ε] → A`.
All rings below may have nilpotents.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory AlgebraicGeometry TrivSqZeroExt

universe u

/-- The ring of dual numbers of a test ring. -/
abbrev dual (R : CommRingCat.{u}) : CommRingCat.{u} := .of (DualNumber R)

/-- The map on dual numbers over a change of test ring. -/
def dualMap {R A : CommRingCat.{u}} (f : R ⟶ A) : dual R ⟶ dual A :=
  CommRingCat.ofHom
    { toFun := fun x : DualNumber R => ((f.hom x.fst, f.hom x.snd) : DualNumber A)
      map_zero' := TrivSqZeroExt.ext (map_zero f.hom) (map_zero f.hom)
      map_one' := TrivSqZeroExt.ext (map_one f.hom) (map_zero f.hom)
      map_add' := fun x y => TrivSqZeroExt.ext (map_add f.hom _ _) (map_add f.hom _ _)
      map_mul' := fun x y => by
        refine TrivSqZeroExt.ext (map_mul f.hom _ _) ?_
        change f.hom (x.fst * y.snd + x.snd * y.fst) =
          f.hom x.fst * f.hom y.snd + f.hom x.snd * f.hom y.fst
        rw [map_add, map_mul, map_mul] }

theorem dualMap_id (R : CommRingCat.{u}) : dualMap (𝟙 R) = 𝟙 _ := rfl

theorem dualMap_comp {R A C : CommRingCat.{u}} (f : R ⟶ A) (g : A ⟶ C) :
    dualMap (f ≫ g) = dualMap f ≫ dualMap g := rfl

/-- The zero section of the infinitesimal test scheme. -/
abbrev zeroSection (R : CommRingCat.{u}) : Spec R ⟶ Spec (dual R) :=
  Spec.map (CommRingCat.ofHom (fstHom R R R).toRingHom)

@[reassoc (attr := simp)]
theorem zeroSection_toBase (R : CommRingCat.{u}) :
    zeroSection R ≫ dualNumberToBase R = 𝟙 _ := by
  rw [zeroSection, dualNumberToBase, ← Spec.map_comp, ← Spec.map_id]
  rfl

@[reassoc]
theorem dualMap_toBase {R A : CommRingCat.{u}} (f : R ⟶ A) :
    Spec.map (dualMap f) ≫ dualNumberToBase R = dualNumberToBase A ≫ Spec.map f := by
  rw [dualNumberToBase, dualNumberToBase, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply TrivSqZeroExt.ext
  · rfl
  · exact map_zero f.hom

/-- The zero section is surjective on underlying spaces, even for a nonreduced base. -/
theorem zeroSection_surjective (R : CommRingCat.{u}) : Surjective (zeroSection R) := by
  have h := Stacks.Smooth.isFirstOrderThickening_specMap
    (CommRingCat.ofHom (fstHom R R R).toRingHom) (fun x => ⟨TrivSqZeroExt.inl x, rfl⟩)
    (by rw [pow_two]; exact ker_fstHom_mul_self_eq_bot (R := R) (M := R))
  exact ⟨(Stacks.Thickenings.isThickening_of_ker_pow_eq_bot _ h.1 h.2).2⟩

end Nyll.ModuliOfCurves.Infinitesimal
