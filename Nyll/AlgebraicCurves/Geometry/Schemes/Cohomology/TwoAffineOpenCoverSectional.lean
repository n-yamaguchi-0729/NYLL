/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.LaurentChart

/-! # Evaluation at a section inside a chart -/

@[expose] public noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open CategoryTheory

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))

/-- The marked sections lie on chart zero and cut out the boundary of chart one. -/
structure IsSectional {ι : Type v} (σ : ι → (Spec (.of R) ⟶ X)) : Prop where
  /-- Each marked map is a section. -/
  comp_eq (i : ι) : σ i ≫ c = 𝟙 _
  /-- The sections land in the first open. -/
  range_subset (i : ι) : Set.range (σ i).base ⊆ (𝒱.U0 : Set X)
  /-- The sections cover exactly the complement of the second open. -/
  compl_eq_iUnion : (𝒱.U1 : Set X)ᶜ = ⋃ i, Set.range (σ i).base
  /-- Distinct sections have disjoint images. -/
  pairwise_disjoint : Pairwise (fun i j => Disjoint (Set.range (σ i).base) (Set.range (σ j).base))

variable {𝒱 c}

/-- A section landing in any open splits its section algebra over the base. -/
def evaluateOnOpen (U : X.Opens) (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _)
    (h : ⊤ ≤ σ ⁻¹ᵁ U) :
    let := algebraOfHom c U
    Γ(X, U) →ₐ[R] R :=
  let := algebraOfHom c U
  let e := Scheme.ΓSpecIso (.of R)
  have retract : c.appLE ⊤ U le_top ≫ σ.appLE U ⊤ h = 𝟙 _ := by
    erw [Scheme.Hom.appLE_comp_appLE]
    change (σ ≫ c).appTop = _
    rw [hσ, Scheme.Hom.id_appTop]
  { (σ.appLE U ⊤ h ≫ e.hom).hom with
    commutes' := fun r => by
      change (e.inv ≫ (c.appLE ⊤ U le_top ≫ σ.appLE U ⊤ h) ≫ e.hom).hom r = r
      rw [retract, Category.id_comp, Iso.inv_hom_id]
      rfl }

/-- Evaluation on chart zero along a section. -/
def sectionAlgHom (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _)
    (hU : Set.range σ.base ⊆ (𝒱.U0 : Set X)) : (𝒱.cover c).A0 →ₐ[R] R :=
  evaluateOnOpen 𝒱.U0 σ hσ (fun x _ => hU ⟨x, rfl⟩)

/-- Residue for the Laurent chart of the marked section. -/
abbrev sectionResidue {ι : Type v} (Λ : ι → (𝒱.cover c).LaurentChart) (i : ι) :
    Ω[(𝒱.cover c).A01⁄R] →ₗ[R] R :=
  (Λ i).residue

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
