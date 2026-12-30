/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Tactic.Choose
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic

/-! # Closed conditions on affine test schemes

Evaluate the rule on each affine chart of any scheme over the target.
The Stacks formula for inverse images identifies this evaluation with
pullback. On a test spectrum vanishing is detected by global sections.
-/

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

section

variable {E : Scheme.{u}}
    (I : ∀ (R : Type u) [CommRing R], (Spec (.of R) ⟶ E) → Ideal R)
    (natural : ∀ (R B : Type u) [CommRing R] [CommRing B] (φ : R →+* B) (s : Spec (.of R) ⟶ E),
      I B (Spec.map (CommRingCat.ofHom φ) ≫ s) = (I R s).map φ)

private noncomputable def equationsOver {X : Scheme.{u}} (s : X ⟶ E)
    (compat : ∀ (R B : Type u) [CommRing R] [CommRing B] (φ : R →+* B) (u : Spec (.of R) ⟶ E),
      I B (Spec.map (CommRingCat.ofHom φ) ≫ u) = (I R u).map φ) : X.IdealSheafData where
  ideal U := I _ (U.property.fromSpec ≫ s)
  map_ideal_basicOpen U r := by
    erw [← compat, CommRingCat.ofHom_hom, ← Category.assoc,
      IsAffineOpen.map_fromSpec U.property (X.affineBasicOpen r).property]
    rfl

private theorem equations_pullback {X : Scheme.{u}} (s : X ⟶ E) :
    (equationsOver I (𝟙 E) natural).comap s = equationsOver I s natural := by
  have neighbourhood (x : X) : ∃ (U : E.affineOpens) (V : X.affineOpens),
      x ∈ V.val ∧ V.val ≤ s ⁻¹ᵁ U.val := by
    obtain ⟨U, aff, mem, _⟩ :=
      exists_isAffineOpen_mem_and_subset (X := E) (x := s x) (U := ⊤) trivial
    obtain ⟨V, av, hx, le⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := s ⁻¹ᵁ U) mem
    exact ⟨⟨U, aff⟩, ⟨V, av⟩, hx, le⟩
  choose U V mem le using neighbourhood
  refine IdealSheafData.ext_of_iSup_eq_top V
    (top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem x⟩) ?_
  intro x
  rw [Stacks.IdealSheaf.ideal_comap_appLE _ s (U x) (V x) (le x)]
  change (I _ ((U x).property.fromSpec ≫ 𝟙 E)).map (s.appLE _ _ (le x)).hom =
    I _ ((V x).property.fromSpec ≫ s)
  rw [Category.comp_id, ← natural, CommRingCat.ofHom_hom,
    IsAffineOpen.SpecMap_appLE_fromSpec s (U x).property (V x).property (le x)]

private theorem equations_vanish {R : Type u} [CommRing R] (s : Spec (.of R) ⟶ E) :
    equationsOver I s natural = ⊥ ↔ I R s = ⊥ := by
  let U : (Spec (.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have detect : equationsOver I s natural = ⊥ ↔ (equationsOver I s natural).ideal U = ⊥ :=
    ⟨fun h => by rw [h]; rfl, fun h => IdealSheafData.ext_of_isAffine h⟩
  rw [detect]
  change I Γ(Spec (.of R), ⊤) ((isAffineOpen_top (Spec (.of R))).fromSpec ≫ s) = ⊥ ↔ _
  rw [IsAffineOpen.fromSpec_top, isoSpec_Spec_inv]
  have base := natural R Γ(Spec (.of R), ⊤) (ΓSpecIso (.of R)).inv.hom s
  rw [CommRingCat.ofHom_hom] at base
  erw [base]
  exact Ideal.map_eq_bot_iff_of_injective
    (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of R)).inv).injective

end

public theorem exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot
    (E : Scheme.{u})
    (I : ∀ (R : Type u) [CommRing R], (Spec (CommRingCat.of R) ⟶ E) → Ideal R)
    (hI : ∀ (R R' : Type u) [CommRing R] [CommRing R'] (ψ : R →+* R') (s : Spec (CommRingCat.of R)
      ⟶ E),
      I R' (Spec.map (CommRingCat.ofHom ψ) ≫ s) = (I R s).map ψ) :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ E), IsClosedImmersion ι ∧
      ∀ (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R) ⟶ E),
        (∃ z : Spec (CommRingCat.of R) ⟶ Z, z ≫ ι = s) ↔ I R s = ⊥ := by
  let J := equationsOver I (𝟙 E) hI
  refine ⟨J.subscheme, J.subschemeι, inferInstance, ?_⟩
  intro R _ s
  rw [← equations_vanish I hI s, ← equations_pullback I hI s, ← le_bot_iff,
    ← IdealSheafData.le_map_iff_comap_le, IdealSheafData.map_bot]
  constructor
  · rintro ⟨z, rfl⟩
    exact J.ker_subschemeι.ge.trans (z.le_ker_comp J.subschemeι)
  · intro h
    have le : J.subschemeι.ker ≤ s.ker := J.ker_subschemeι.le.trans h
    exact ⟨IsClosedImmersion.lift J.subschemeι s le, IsClosedImmersion.lift_fac _ _ _⟩

end AlgebraicGeometry.Scheme
