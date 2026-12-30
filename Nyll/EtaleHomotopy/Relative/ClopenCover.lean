/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.MarkedNeighborhood

/-!
# Extend an étale covering across a clopen complement

For an étale surjection over a clopen subscheme, adjoining the complement
gives an étale surjection over the ambient scheme. Any lift along this
extended cover of a map into the clopen part determines a lift through
the original cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {X A B : Scheme.{u}}

/-- Extend a covering of a clopen subscheme, retaining the indicated
factorization property for any test scheme. -/
theorem exists_cover_of_clopen (j : A ⟶ X) [IsOpenImmersion j] (hj : IsClopen (Set.range j))
    (p : B ⟶ A) [Etale p] [Surjective p] :
    ∃ (Z : Scheme.{u}) (q : Z ⟶ X), Etale q ∧ Surjective q ∧
      ∀ (S : Scheme.{u}) (a : S ⟶ A) (b : S ⟶ Z), b ≫ q = a ≫ j →
        ∃ c : S ⟶ B, c ≫ p = a := by
  let C : X.Opens := ⟨(Set.range j)ᶜ, hj.isClosed.isOpen_compl⟩
  let Z := B ⨿ (C : Scheme.{u})
  let q : Z ⟶ X := coprod.desc (p ≫ j) C.ι
  have l : (coprod.inl : B ⟶ Z) ≫ q = p ≫ j := coprod.inl_desc _ _
  have r : (coprod.inr : (C : Scheme.{u}) ⟶ Z) ≫ q = C.ι := coprod.inr_desc _ _
  refine ⟨Z, q, etale_coprod _ _ inferInstance inferInstance, ?_, ?_⟩
  · constructor
    intro x
    by_cases h : x ∈ Set.range j
    · obtain ⟨a, rfl⟩ := h
      obtain ⟨b, rfl⟩ := p.surjective a
      exact ⟨(coprod.inl : B ⟶ Z) b, congrArg (fun g : B ⟶ X => g b) l⟩
    · let c : (C : Scheme.{u}) := ⟨x, h⟩
      exact ⟨(coprod.inr : (C : Scheme.{u}) ⟶ Z) c,
        congrArg (fun g : (C : Scheme.{u}) ⟶ X => g c) r⟩
  · intro S a b e
    have hb : Set.range b ⊆ Set.range (coprod.inl : B ⟶ Z) := by
      rintro _ ⟨s, rfl⟩
      rw [(isCompl_range_inl_inr B (C : Scheme.{u})).eq_compl]
      rintro ⟨c, hc⟩
      have h : C.ι c = j (a s) := by
        rw [← r, Scheme.Hom.comp_apply, hc, ← Scheme.Hom.comp_apply, e]
        rfl
      exact c.property ⟨a s, h.symm⟩
    let c := IsOpenImmersion.lift (coprod.inl : B ⟶ Z) b hb
    have hc : c ≫ coprod.inl = b := IsOpenImmersion.lift_fac _ _ _
    refine ⟨c, (cancel_mono j).mp ?_⟩
    rw [Category.assoc, ← l, ← Category.assoc, hc, e]

end EtaleHomotopy
