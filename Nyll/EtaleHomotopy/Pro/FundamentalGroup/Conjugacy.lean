/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Pro
public import Mathlib.CategoryTheory.Conj

/-!
# Conjugacy of representations of a pro-group

For a fixed object of a coefficient category, consider morphisms from
a pro-group to its automorphism group modulo change of trivialization.
The equivalence relation takes place on the colimit of the stage maps.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe w t u s

namespace EtaleHomotopy.ProSSet

variable {A : Type s} [Category.{u} A]

variable (G : Pro.{w, t} GrpCat.{u}) {T : A}

/-- The homomorphism of automorphism groups induced by a change of fiber. -/
def conjugation (α : T ≅ T) : GrpCat.of (Aut T) ⟶ GrpCat.of (Aut T) :=
  GrpCat.ofHom α.conjAut.toMonoidHom

/-- The trivial change of fiber gives the identity. -/
theorem conjugation_refl (T : A) : conjugation (Iso.refl T) = 𝟙 _ := by
  refine GrpCat.ext fun γ ↦ Aut.ext (Iso.ext ?_)
  change ((Iso.refl T).conjAut γ).asIso.hom = γ.asIso.hom
  rw [Iso.conjAut_hom, Iso.refl_conj]
  rfl

/-- Successive changes of fiber compose. -/
theorem conjugation_trans (α β : T ≅ T) :
    conjugation (α ≪≫ β) = conjugation α ≫ conjugation β :=
  GrpCat.ext fun γ ↦ Iso.trans_conjAut α β γ

/-- Conjugacy by a change of the identification of the fiber. -/
def representationSetoid (T : A) : Setoid (G.To (GrpCat.of (Aut T))) where
  r ρ σ := ∃ α : T ≅ T, G.post (conjugation α) ρ = σ
  iseqv :=
    { refl := fun ρ ↦ ⟨Iso.refl T, by rw [conjugation_refl, Pro.post_id]⟩
      symm := by
        rintro _ _ ⟨α, rfl⟩
        exact ⟨α.symm, by rw [← Pro.post_comp, ← conjugation_trans, Iso.self_symm_id,
          conjugation_refl, Pro.post_id]⟩
      trans := by
        rintro _ _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
        exact ⟨α ≪≫ β, by rw [conjugation_trans, Pro.post_comp]⟩ }

/-- Conjugacy classes of representations of a pro-group on a fixed object. -/
abbrev RepresentationClasses (T : A) := Quotient (representationSetoid G T)

/-- Equality of conjugacy classes may be tested at a common refinement. -/
theorem representationClasses_eq_iff {i j : G.I} (ρ : G.diagram.obj i ⟶ GrpCat.of (Aut T))
    (σ : G.diagram.obj j ⟶ GrpCat.of (Aut T)) :
    Quotient.mk (representationSetoid G T) (G.stage i ρ) = Quotient.mk _ (G.stage j σ) ↔
      ∃ (k : G.I) (a : k ⟶ i) (b : k ⟶ j) (α : T ≅ T),
        G.diagram.map a ≫ ρ ≫ conjugation α = G.diagram.map b ≫ σ := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨α, h⟩
    obtain ⟨k, a, b, e⟩ := G.stage_eq_iff.mp h
    exact ⟨k, a, b, α, e⟩
  · rintro ⟨k, a, b, α, h⟩
    exact ⟨α, G.stage_eq_iff.mpr ⟨k, a, b, h⟩⟩

end EtaleHomotopy.ProSSet
