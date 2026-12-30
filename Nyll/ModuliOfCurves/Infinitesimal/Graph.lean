/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.Specialization
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Affine tests of the dual-number family

Each affine point of the original scheme has a canonical infinitesimal lift
to the base change. Every affine point of the base change factors through
such a lift, including all the points over rings with nilpotents.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory AlgebraicGeometry

universe u

variable {K R A : CommRingCat.{u}} {X Z : Scheme.{u}}
  {π : Z ⟶ X} {b : Z ⟶ Spec (dual K)} {p : X ⟶ Spec K}
  (sq : IsPullback π b p (dualNumberToBase K))

/-- The canonical lift to the base change of an affine point. -/
def graph (q : Spec R ⟶ X) : Spec (dual R) ⟶ Z :=
  sq.lift (dualNumberToBase R ≫ q) (Spec.map (dualMap (Spec.preimage (q ≫ p))))
    (by rw [dualMap_toBase, Spec.map_preimage, Category.assoc])

@[reassoc (attr := simp)]
theorem graph_fst (q : Spec R ⟶ X) : graph sq q ≫ π = dualNumberToBase R ≫ q :=
  sq.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem graph_snd (q : Spec R ⟶ X) :
    graph sq q ≫ b = Spec.map (dualMap (Spec.preimage (q ≫ p))) :=
  sq.lift_snd _ _ _

theorem graph_natural (f : R ⟶ A) (q : Spec R ⟶ X) :
    Spec.map (dualMap f) ≫ graph sq q = graph sq (Spec.map f ≫ q) := by
  apply sq.hom_ext
  · rw [Category.assoc, graph_fst, graph_fst, dualMap_toBase_assoc]
  · rw [Category.assoc, graph_snd, graph_snd, Category.assoc,
      Spec.preimage_comp (Spec.map f), Spec.preimage_map, dualMap_comp, Spec.map_comp]

theorem zeroSection_dualMap (f : K ⟶ R) :
    zeroSection R ≫ Spec.map (dualMap f) = Spec.map f ≫ zeroSection K := by
  rw [zeroSection, zeroSection, ← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem graph_reduced (q : Spec R ⟶ X) :
    zeroSection R ≫ graph sq q ≫ b = (q ≫ p) ≫ zeroSection K := by
  rw [graph_snd, zeroSection_dualMap, Spec.map_preimage]

theorem graph_section (s : Spec K ⟶ X) (hs : s ≫ p = 𝟙 _) :
    graph sq s ≫ b = 𝟙 _ := by
  rw [graph_snd, hs, Spec.preimage_id, dualMap_id, Spec.map_id]

/-- Every affine point of the thickening is obtained by substituting a
square-zero element in its underlying point's canonical lift. -/
theorem graph_specialize (r : Spec R ⟶ Z) :
    Spec.map (specialize (Spec.preimage (r ≫ b))) ≫ graph sq (r ≫ π) = r := by
  apply sq.hom_ext
  · rw [Category.assoc, graph_fst, specialize_toBase_assoc]
  · rw [Category.assoc, graph_snd, ← Spec.map_comp, dualMap_specialize, Spec.map_preimage]
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc, Category.assoc, sq.w]
    rfl

end Nyll.ModuliOfCurves.Infinitesimal
