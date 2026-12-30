/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.AffineVectorField
public import StacksFrontier.AlgebraicGeometry.Curves.SheafDerivationAffine
public import StacksFrontier.AlgebraicGeometry.Curves.SheafDerivationDescent

/-!
# The derivation associated to a natural displacement

The affine coefficients glue on every open by the sheaf axiom.
The resulting morphism of presheaves gives a derivation over the
inverse image of the structure sheaf of the field.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal.AffineVectorField

open CategoryTheory AlgebraicGeometry Stacks.Curves

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  (v : AffineVectorField p) {U V : X.Opens}

theorem exists_onSection (U : X.Opens) (s : Γ(X, U)) :
    ∃ t : Γ(X, U), ∀ (V : X.affineOpens) (i : V.val ≤ U),
      restrict i t = v.coefficient V.property (restrict i s) := by
  refine (glue_affine (U := U)
    (fun V i => v.coefficient V.property (restrict i s)) ?_).exists
  intro V W i j
  rw [v.coefficient_restrict V.property W.property, restrict_restrict]

/-- The glued coefficient on an arbitrary open. -/
def onSection (U : X.Opens) (s : Γ(X, U)) : Γ(X, U) :=
  (v.exists_onSection U s).choose

theorem restrict_onSection (hV : IsAffineOpen V) (i : V ≤ U) (s : Γ(X, U)) :
    restrict i (v.onSection U s) = v.coefficient hV (restrict i s) :=
  (v.exists_onSection U s).choose_spec ⟨V, hV⟩ i

theorem onSection_affine (hU : IsAffineOpen U) (s : Γ(X, U)) :
    v.onSection U s = v.coefficient hU s := by
  have hi (s : Γ(X, U)) : restrict (le_refl U) s = s := by
    change (X.presheaf.map (𝟙 _)) s = s
    rw [X.presheaf.map_id]
    rfl
  simpa only [hi] using v.restrict_onSection hU (le_refl U) s

theorem onSection_restrict (i : V ≤ U) (s : Γ(X, U)) :
    v.onSection V (restrict i s) = restrict i (v.onSection U s) := by
  apply eq_of_affine_restrict
  intro W j
  rw [v.restrict_onSection W.property, restrict_restrict, restrict_restrict,
    v.restrict_onSection W.property]

theorem onSection_add (U : X.Opens) (s t : Γ(X, U)) :
    v.onSection U (s + t) = v.onSection U s + v.onSection U t := by
  apply eq_of_affine_restrict
  intro W j
  simp only [v.restrict_onSection W.property, map_add]
  exact v.coefficient_add W.property _ _

theorem onSection_mul (U : X.Opens) (s t : Γ(X, U)) :
    v.onSection U (s * t) = s * v.onSection U t + t * v.onSection U s := by
  apply eq_of_affine_restrict
  intro W j
  simp only [v.restrict_onSection W.property, map_add, map_mul]
  exact v.coefficient_mul W.property _ _

theorem onSection_one (U : X.Opens) : v.onSection U 1 = 0 := by
  apply eq_of_affine_restrict
  intro W j
  rw [v.restrict_onSection W.property, map_one, map_zero]
  exact v.coefficient_one W.property

theorem onSection_app (W : (Spec (.of k)).Opens) (b : Γ(Spec (.of k), W)) :
    v.onSection (p ⁻¹ᵁ W) ((p.app W).hom b) = 0 := by
  rcases opens_eq_bot_or_eq_top W with rfl | rfl
  · exact TopCat.Presheaf.IsSheaf.section_ext X.sheaf.property fun _ hx => hx.elim
  · apply eq_of_affine_restrict
    intro V i
    rw [v.restrict_onSection V.property, map_zero]
    exact v.coefficient_from_base V.property b

/-- A derivation of the presheaf over the constant presheaf of integers. -/
def data : PresheafOfModulesOfCommRing.Derivation' (SheafOfModules.unit X.ringCatSheaf).val
    (AlgebraicGeometry.SheafOfModules.constIntMap X.presheaf) where
  d {W} := AddMonoidHom.mk' (fun s => v.onSection W.unop s) (v.onSection_add W.unop)
  d_mul {W} a b := v.onSection_mul W.unop a b
  d_map {_ _} f x := v.onSection_restrict f.unop.le x
  d_app {W} a :=
    AlgebraicGeometry.SheafOfModules.constIntMap_app_eq_zero
      (AddMonoidHom.mk' (fun s => v.onSection W.unop s) (v.onSection_add W.unop))
      (v.onSection_one W.unop) a

/-- The relative vector field on the entire scheme. -/
def derivation : SheafDerivationOf p :=
  AlgebraicGeometry.SheafOfModules.ofComorphism p v.data v.onSection_app

theorem derivation_affine (hU : IsAffineOpen U) (s : Γ(X, U)) :
    v.derivation.onSections s = v.coefficient hU s :=
  v.onSection_affine hU s

end Nyll.ModuliOfCurves.Infinitesimal.AffineVectorField
