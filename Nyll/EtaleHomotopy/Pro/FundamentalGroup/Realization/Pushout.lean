/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Gluing

/-!
# Gluing on simplicial pushouts

Pushouts of simplicial sets are pointwise. This handles the edge labels
and the triangle equations separately. In particular no injectivity is
needed for this strict gluing statement.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EdgeCocycle

variable {A B D P : SSet.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}

/-- Arbitrary labels on the simplices of a fixed dimension glue along a pushout. -/
theorem glues_of_isPushout (h : IsPushout t l r b) (n : ℕ) (M : Type u) :
    Glues (restrictLabel (M := M) n t) (restrictLabel n l)
      (restrictLabel n r) (restrictLabel n b) := by
  have s := h.map ((evaluation _ _).obj (op ⦋n⦌))
  constructor
  · intro x y e
    have w : t.app (op ⦋n⦌) ≫ TypeCat.ofHom x = l.app (op ⦋n⦌) ≫ TypeCat.ofHom y :=
      ConcreteCategory.hom_ext _ _ (congrFun e)
    let p : P _⦋n⦌ ⟶ M := s.desc (TypeCat.ofHom x) (TypeCat.ofHom y) w
    exact ⟨p, funext (ConcreteCategory.congr_hom (s.inl_desc _ _ w)),
      funext (ConcreteCategory.congr_hom (s.inr_desc _ _ w))⟩
  · intro p q hp hq
    have e : TypeCat.ofHom p = TypeCat.ofHom q :=
      s.hom_ext (ConcreteCategory.hom_ext _ _ (congrFun hp))
        (ConcreteCategory.hom_ext _ _ (congrFun hq))
    exact funext (ConcreteCategory.congr_hom e)

private theorem flat_restrict {G : Type u} [Group G] (f : B ⟶ P)
    (z : P _⦋1⦌ → G) (c : EdgeCocycle G B) (e : restrictLabel 1 f z = c.c) :
    restrictLabel 2 f (fun t ↦ z (P.δ 1 t)) =
      restrictLabel 2 f (fun t ↦ z (P.δ 0 t) * z (P.δ 2 t)) := by
  funext t
  change z (P.δ 1 (f.app _ t)) = z (P.δ 0 (f.app _ t)) * z (P.δ 2 (f.app _ t))
  rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
  change restrictLabel 1 f z _ = restrictLabel 1 f z _ * restrictLabel 1 f z _
  rw [e]
  exact c.cocycle t

/-- Cocycles and vertex labels satisfy strict gluing on a simplicial pushout. -/
theorem Gluing.of_isPushout (G : Type u) [Group G] (h : IsPushout t l r b) :
    Gluing G t l r b where
  vertices := glues_of_isPushout h 0 G
  cocycles :=
    { lift := by
        intro x y e
        obtain ⟨z, hx, hy⟩ := (glues_of_isPushout h 1 G).lift x.c y.c (congrArg c e)
        have hz := (glues_of_isPushout h 2 G).ext
          (flat_restrict r z x hx) (flat_restrict b z y hy)
        exact ⟨⟨z, congrFun hz⟩, EdgeCocycle.ext hx, EdgeCocycle.ext hy⟩
      ext := fun hr hb ↦ EdgeCocycle.ext ((glues_of_isPushout h 1 G).ext
        (congrArg c hr) (congrArg c hb)) }

end EtaleHomotopy.EdgeCocycle
