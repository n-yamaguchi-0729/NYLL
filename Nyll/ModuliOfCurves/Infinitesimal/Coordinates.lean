/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.AffineSections

/-!
# Evaluation of functions on arbitrary affine tests

A point with values in a test ring need only factor through the open
on which the section is defined. For affine opens we use the uniqueness
of the factorization through their spectra.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {R A : CommRingCat.{u}} {U V : X.Opens}

/-- Evaluation on an affine test factoring through `U`. -/
def coordinates (q : Spec R ⟶ X) (h : ∀ x, q x ∈ U) : Γ(X, U) ⟶ R :=
  q.appLE U ⊤ (fun x _ => h x) ≫ (Scheme.ΓSpecIso R).hom

theorem coordinates_factor (hU : IsAffineOpen U) (q : Spec R ⟶ X) (h : ∀ x, q x ∈ U) :
    Spec.map (coordinates q h) ≫ hU.fromSpec = q := by
  rw [coordinates, Spec.map_comp, Category.assoc]
  refine (congrArg (Spec.map (Scheme.ΓSpecIso R).hom ≫ ·)
    (IsAffineOpen.SpecMap_appLE_fromSpec q hU (isAffineOpen_top _) (fun x _ => h x))).trans ?_
  rw [IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

theorem coordinates_eq (hU : IsAffineOpen U) (q : Spec R ⟶ X)
    (h : ∀ x, q x ∈ U) (f : Γ(X, U) ⟶ R) (hf : Spec.map f ≫ hU.fromSpec = q) :
    coordinates q h = f := by
  apply Spec.map_injective
  exact (cancel_mono hU.fromSpec).mp ((coordinates_factor hU q h).trans hf.symm)

theorem coordinates_comp (hU : IsAffineOpen U) (q : Spec R ⟶ X) (h : ∀ x, q x ∈ U)
    (f : R ⟶ A) (r : Spec A ⟶ X) (hr : ∀ x, r x ∈ U) (e : Spec.map f ≫ q = r) :
    coordinates r hr = coordinates q h ≫ f := by
  apply coordinates_eq hU
  rw [Spec.map_comp, Category.assoc, coordinates_factor hU, e]

theorem coordinates_restrict (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (i : V ≤ U) (q : Spec R ⟶ X) (h : ∀ x, q x ∈ V) :
    coordinates q (fun x => i (h x)) =
      X.presheaf.map (homOfLE i).op ≫ coordinates q h := by
  apply coordinates_eq hU
  rw [Spec.map_comp, Category.assoc, IsAffineOpen.map_fromSpec hU hV, coordinates_factor hV]

theorem mem_fromSpec (hU : IsAffineOpen U) : ∀ x, hU.fromSpec x ∈ U := by
  intro x
  have h : x ∈ hU.fromSpec ⁻¹ᵁ U := by rw [hU.fromSpec_preimage_self]; trivial
  exact h

theorem coordinates_fromSpec (hU : IsAffineOpen U) :
    coordinates hU.fromSpec (mem_fromSpec hU) = 𝟙 _ :=
  coordinates_eq hU _ _ _ (by rw [Spec.map_id, Category.id_comp])

end Nyll.ModuliOfCurves.Infinitesimal
