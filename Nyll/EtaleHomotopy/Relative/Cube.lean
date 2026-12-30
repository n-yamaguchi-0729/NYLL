/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Square

/-!
# The pullback sublemma for relative hypercovers

Friedlander, *Fibrations in étale homotopy theory*, Proposition 1.2.
In a commutative cube, assume the top and bottom faces are levelwise
pullbacks. If the right face is special, then the left face is special.
The opposite side can be any square. This form also applies to the
pullback of the endpoint maps in Proposition 1.4.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.EtaleDiagram.IsSpecialSquare

variable {X Y : Scheme.{u}} {I : ℕ → Prop} [Downward I]
  {A B C D : EtaleDiagram X I} {E F G H : EtaleDiagram Y I} {f : X ⟶ Y}
  {l₁ : A.Hom B (𝟙 X)} {l₂ : A.Hom C (𝟙 X)}
  {a₁ : B.Hom D (𝟙 X)} {a₂ : C.Hom D (𝟙 X)}
  {r₁ : E.Hom F (𝟙 Y)} {r₂ : E.Hom G (𝟙 Y)}
  {b₁ : F.Hom H (𝟙 Y)} {b₂ : G.Hom H (𝟙 Y)}
  {p : A.Hom E f} {q : B.Hom F f} {r : C.Hom G f} {s : D.Hom H f}

/-- Specialness of the pullback of a morphism of relative hypercovers. -/
theorem pullback (h : IsSpecialSquare a₂ b₂ r s)
    (hl : ∀ n hn, IsPullback (l₁.app n hn) (l₂.app n hn) (a₁.app n hn) (a₂.app n hn))
    (hr : ∀ n hn, IsPullback (r₁.app n hn) (r₂.app n hn) (b₁.app n hn) (b₂.app n hn))
    (hw : ∀ n hn, a₁.app n hn ≫ s.app n hn = q.app n hn ≫ b₁.app n hn)
    (h₁ : ∀ n hn, l₁.app n hn ≫ q.app n hn = p.app n hn ≫ r₁.app n hn)
    (h₂ : ∀ n hn, l₂.app n hn ≫ r.app n hn = p.app n hn ≫ r₂.app n hn) :
    IsSpecialSquare l₁ r₁ p q := by
  refine ⟨h₁, ?_⟩
  intro P i n hn z t v ht hv he
  have hm := isPullback_matchingMap (l₁.prior n hn) (l₂.prior n hn)
    (a₁.prior n hn) (a₂.prior n hn) (fun j hj => hl j (Downward.lt hj hn))
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := h.exists_lift (z ≫ (l₂.prior n hn).matchingMap)
    (t ≫ a₁.app n hn) (v ≫ r₂.app n hn)
    (by rw [Category.assoc, ← hm.w, ← Category.assoc, ht, Category.assoc, Category.assoc,
      a₁.comparison_naturality])
    (by rw [Category.assoc, matching_w h₂, ← Category.assoc, hv, Category.assoc, Category.assoc,
      r₂.comparison_naturality])
    (by rw [Category.assoc, hw, ← Category.assoc, he, Category.assoc, Category.assoc, (hr n hn).w])
  refine ⟨(hl n hn).lift t w hw₂.symm, hm.hom_ext ?_ ?_, (hl n hn).lift_fst _ _ _,
    (hr n hn).hom_ext ?_ ?_⟩
  · rw [Category.assoc, ← l₁.comparison_naturality, IsPullback.lift_fst_assoc, ht]
  · rw [Category.assoc, ← l₂.comparison_naturality, IsPullback.lift_snd_assoc, hw₁]
  · rw [Category.assoc, ← h₁, IsPullback.lift_fst_assoc, he]
  · rw [Category.assoc, ← h₂, IsPullback.lift_snd_assoc, hw₃]

end EtaleHomotopy.EtaleDiagram.IsSpecialSquare
