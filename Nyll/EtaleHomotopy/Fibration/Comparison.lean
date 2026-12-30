/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.AtlasAction

/-!
# Comparison of two realizations of a Čech cocycle

An equivariant isomorphism taking one section to another is unique
and exists when their transition functions agree. We also give the
criterion in terms of arbitrary generalized points of the overlap.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

open Labels Copies

variable {G : Type u} [Group G] {S U : Scheme.{u}} {f : U ⟶ S} {C : CoverCocycle G f}

namespace CoverCocycle.Realization

variable (R R' : C.Realization)

@[reassoc]
theorem orbit_act (g : G) :
    R.P.orbit R.s ≫ R.P.act g = Atlas.right U g ≫ R.P.orbit R.s := by
  apply Copies.hom_ext
  intro i
  rw [Atlas.ι_right_assoc, RightSpace.orbit, Copies.desc, Copies.ι, Copies.ι,
    Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, R.P.mul, Category.assoc]

variable [Etale f] [Surjective f]

/-- The comparison map of two schemes with identical gluing data. -/
def compare : R.P.Y ⟶ R'.P.Y := R.atlas.desc _ R'.atlas.transition

@[reassoc]
theorem orbit_compare : R.P.orbit R.s ≫ R.compare R' = R'.P.orbit R'.s :=
  R.atlas.chart_desc _ R'.atlas.transition

theorem compare_inv : R.compare R' ≫ R'.compare R = 𝟙 _ := by
  have : Epi (R.P.orbit R.s) := inferInstanceAs (Epi R.atlas.chart)
  rw [← cancel_epi (R.P.orbit R.s), orbit_compare_assoc, orbit_compare, Category.comp_id]

/-- The canonical isomorphism fixing the trivializations. -/
def iso : R.P.Iso R'.P where
  e := ⟨R.compare R', R'.compare R, R.compare_inv R', R'.compare_inv R⟩
  over := by
    have : Epi (R.P.orbit R.s) := inferInstanceAs (Epi R.atlas.chart)
    change R.compare R' ≫ R'.P.p = R.P.p
    rw [← cancel_epi (R.P.orbit R.s), orbit_compare_assoc]
    exact R'.atlas.chart_over.trans R.atlas.chart_over.symm
  equivariant g := by
    have : Epi (R.P.orbit R.s) := inferInstanceAs (Epi R.atlas.chart)
    change R.P.act g ≫ R.compare R' = R.compare R' ≫ R'.P.act g
    rw [← cancel_epi (R.P.orbit R.s), orbit_act_assoc, orbit_compare, orbit_compare_assoc,
      orbit_act]

@[reassoc]
theorem section_iso : R.s ≫ (R.iso R').e.hom = R'.s := by
  have h := congrArg (ι U (1 : G) ≫ ·) (R.orbit_compare R')
  rw [RightSpace.orbit, RightSpace.orbit, Copies.desc, Copies.desc, Copies.ι,
    Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, R.P.one, R'.P.one, Category.comp_id,
    Category.comp_id] at h
  exact h

end CoverCocycle.Realization

namespace RightSpace

open CoverCocycle

variable {P Q : RightSpace G S} {s : U ⟶ P.Y} {t : U ⟶ Q.Y} [Etale f] [Surjective f]

theorem Trivializes.iso_ext (hs : P.Trivializes f s) {a b : P.Iso Q}
    (h : s ≫ a.e.hom = s ≫ b.e.hom) : a = b := by
  let R : (ofSection hs).Realization := ⟨P, s, hs, ofSection_transition hs⟩
  have : Epi (P.orbit s) := inferInstanceAs (Epi R.atlas.chart)
  apply RightSpace.Iso.ext
  rw [← cancel_epi (P.orbit s)]
  apply Copies.hom_ext
  intro g
  rw [orbit, Copies.desc, Copies.ι, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc,
    Category.assoc, Category.assoc, a.equivariant, b.equivariant, ← Category.assoc,
    ← Category.assoc, h]

/-- Compatibility on double overlaps gives a unique equivariant isomorphism. -/
theorem existsUnique_iso_of_sections (hs : P.Trivializes f s) (ht : Q.Trivializes f t)
    (h : ∀ {T : Scheme.{u}} (x y : T ⟶ U), x ≫ f = y ≫ f → ∀ a : Labels T G,
      P.shift (y ≫ s) a = x ≫ s → Q.shift (y ≫ t) a = x ≫ t) :
    ∃! φ : P.Iso Q, s ≫ φ.e.hom = t := by
  let R : (ofSection hs).Realization := ⟨P, s, hs, ofSection_transition hs⟩
  let R' : (ofSection hs).Realization :=
    ⟨Q, t, ht, fun x y e => h _ _ e _ (ofSection_transition hs x y e)⟩
  exact ⟨R.iso R', R.section_iso R', fun _ e => hs.iso_ext (e.trans (R.section_iso R').symm)⟩

end RightSpace

end EtaleHomotopy
