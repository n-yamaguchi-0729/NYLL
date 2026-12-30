/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sections specified on the affine basis

We glue the coefficients of dual-number-valued points over all affine
opens of a scheme. Intersections of affine opens need not be affine.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

variable {X : Scheme.{u}} {U V W : X.Opens}

/-- Restriction in the structure sheaf, as a ring homomorphism. -/
abbrev restrict (i : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE i).op).hom

theorem restrict_restrict (i : V ≤ U) (j : W ≤ V) (s : Γ(X, U)) :
    restrict j (restrict i s) = restrict (j.trans i) s := by
  change (X.presheaf.map (homOfLE j).op) ((X.presheaf.map (homOfLE i).op) s) = _
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  rfl

theorem eq_of_affine_restrict {s t : Γ(X, U)}
    (h : ∀ (V : X.affineOpens) (i : V.val ≤ U), restrict i s = restrict i t) : s = t := by
  refine TopCat.Presheaf.IsSheaf.section_ext X.sheaf.property fun x hx => ?_
  obtain ⟨V, hV, hxV, hi⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (U := U) hx
  exact ⟨V, hi, hxV, h ⟨V, hV⟩ hi⟩

/-- Sections on all affine subopens which agree under restriction glue uniquely. -/
theorem glue_affine (s : ∀ (V : X.affineOpens), V.val ≤ U → Γ(X, V.val))
    (h : ∀ (V W : X.affineOpens) (i : V.val ≤ U) (j : W.val ≤ V.val),
      restrict j (s V i) = s W (j.trans i)) :
    ∃! t : Γ(X, U), ∀ (V : X.affineOpens) (i : V.val ≤ U), restrict i t = s V i := by
  let I := {V : X.affineOpens // V.val ≤ U}
  let F : I → X.Opens := fun V => V.val.val
  have hc : U ≤ iSup F := by
    intro x hx
    obtain ⟨V, hV, hxV, hi⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (U := U) hx
    exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hi⟩, hxV⟩
  have hh : TopCat.Presheaf.IsCompatible X.presheaf F (fun i => s i.val i.property) := by
    intro i j
    change restrict (inf_le_left : F i ⊓ F j ≤ F i) (s i.val i.property) =
      restrict (inf_le_right : F i ⊓ F j ≤ F j) (s j.val j.property)
    apply eq_of_affine_restrict
    intro W hW
    rw [restrict_restrict, restrict_restrict]
    exact (h i.val W i.property (hW.trans inf_le_left)).trans
      (h j.val W j.property (hW.trans inf_le_right)).symm
  obtain ⟨t, ht, -⟩ := X.sheaf.existsUnique_gluing' F U (fun i => homOfLE i.property) hc
    (fun i => s i.val i.property) hh
  exact ⟨t, fun V i => ht ⟨V, i⟩,
    fun _ ha => eq_of_affine_restrict fun V i => (ha V i).trans (ht ⟨V, i⟩).symm⟩

end Nyll.ModuliOfCurves.Infinitesimal
