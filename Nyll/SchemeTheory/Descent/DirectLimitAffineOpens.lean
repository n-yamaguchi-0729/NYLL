/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Spec
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-! # Open containment at a finite stage of an affine inverse limit -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe u

/-- An open containing the image of the limit spectrum already contains the image of a later
stage spectrum under its given transition map. -/
theorem exists_forall_specMap_base_mem_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) (W : (Spec (CommRingCat.of (G i))).Opens)
    (hW : ∀ p : Spec (CommRingCat.of R), (Spec.map (CommRingCat.ofHom (g i))).base p ∈ W) :
    ∃ (j : ι) (hij : i ≤ j), ∀ q : Spec (CommRingCat.of (G j)),
      (Spec.map (CommRingCat.ofHom (φ i j hij))).base q ∈ W := by
  let F := Scheme.SectionDirectLimit.ringDiagram φ
  let c := Scheme.SectionDirectLimit.ringCocone φ g hR
  have hc := Scheme.SectionDirectLimit.isColimitRingCocone φ g hR
  let D : ιᵒᵖ ⥤ Scheme.{u} := F.op ⋙ Scheme.Spec
  let s : Cone D := Scheme.Spec.mapCone c.op
  have hs : IsLimit s := isLimitOfPreserves Scheme.Spec hc.op
  have (j : ιᵒᵖ) : IsAffine (D.obj j) := inferInstanceAs (IsAffine (Spec _))
  have {j k : ιᵒᵖ} (a : j ⟶ k) : IsAffineHom (D.map a) := isAffineHom_of_isAffine _
  have (j : ιᵒᵖ) : CompactSpace (D.obj j) := inferInstanceAs (CompactSpace (Spec _))
  have htop : s.π.app (op i) ⁻¹ᵁ W = ⊤ := top_unique fun p _ => hW p
  obtain ⟨j, a, ha⟩ := exists_map_eq_top D s hs W htop
  exact ⟨j.unop, a.unop.le, fun q => ha.ge (Set.mem_univ q)⟩

end AlgebraicGeometry
