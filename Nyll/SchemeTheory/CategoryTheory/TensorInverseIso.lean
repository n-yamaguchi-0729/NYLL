/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Comparing inverses for tensor products -/

@[expose] public section

namespace CategoryTheory.MonoidalCategory

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- Change the object evaluated against Q, fixing the Q factor. -/
def tensorInverseOfIso {X Y Q : 𝒞} (eX : X ≅ Y) (hQ : X ⊗ Q ≅ 𝟙_ 𝒞) : Y ⊗ Q ≅ 𝟙_ 𝒞 :=
  (eX.symm ⊗ᵢ Iso.refl Q) ≪≫ hQ

/-- A left and a right tensor inverse agree by associativity. -/
def compareTensorInverseSides {X L R : 𝒞} (l : L ⊗ X ≅ 𝟙_ 𝒞) (r : X ⊗ R ≅ 𝟙_ 𝒞) :
    R ≅ L :=
  (λ_ R).symm ≪≫ (l.symm ⊗ᵢ Iso.refl R) ≪≫ α_ L X R ≪≫ (Iso.refl L ⊗ᵢ r) ≪≫ ρ_ L

/-- Compare right inverses by turning the second one into a left inverse. -/
def tensorInverseIsoOfIso [SymmetricCategory 𝒞] {X X' Q Q' : 𝒞} (eX : X ≅ X')
    (hQ : X ⊗ Q ≅ 𝟙_ 𝒞) (hQ' : X' ⊗ Q' ≅ 𝟙_ 𝒞) : Q ≅ Q' :=
  compareTensorInverseSides ((β_ Q' X') ≪≫ hQ') (tensorInverseOfIso eX hQ)

end CategoryTheory.MonoidalCategory
