/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.RestrictionAdjunctions
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Joint detection of exactness by restriction

The restrictions to ordinary small étale sites are jointly faithful.
With abelian coefficients they preserve and jointly reflect exactness,
including short exactness. This supplies the first step of Friedlander's
proof of Proposition 2.2 in *Étale Homotopy of Simplicial Schemes*.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J]

open CategoryTheory.Limits Opposite

variable {X : J ⥤ Scheme.{u}} {C : Type*} [Category* C]
  {F G : Sheaf (etaleTopology X) C}

/-- To compare maps of sheaves it suffices to compare them at all levels. -/
theorem hom_ext_of_restrict {f g : F ⟶ G}
    (h : ∀ n, (restrictSheaf X n C).map f = (restrictSheaf X n C).map g) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact NatTrans.congr_app (congrArg (fun l ↦ l.hom) (h U.unop.level)) (op U.unop.obj)

/-- A sheaf is zero as soon as all its restrictions are zero. -/
theorem isZero_of_restrict [Preadditive C]
    (h : ∀ n, IsZero ((restrictSheaf X n C).obj F)) : IsZero F := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply hom_ext_of_restrict
  exact fun n ↦ (h n).eq_of_src _ _

/-- A map is a monomorphism if every restriction is. -/
theorem mono_of_restrict (f : F ⟶ G)
    (h : ∀ n, Mono ((restrictSheaf X n C).map f)) : Mono f where
  right_cancellation a b e := by
    apply hom_ext_of_restrict
    intro n
    apply (cancel_mono ((restrictSheaf X n C).map f)).mp
    rw [← Functor.map_comp, ← Functor.map_comp, e]

/-- A map is an epimorphism if every restriction is. -/
theorem epi_of_restrict (f : F ⟶ G)
    (h : ∀ n, Epi ((restrictSheaf X n C).map f)) : Epi f where
  left_cancellation a b e := by
    apply hom_ext_of_restrict
    intro n
    apply (cancel_epi ((restrictSheaf X n C).map f)).mp
    rw [← Functor.map_comp, ← Functor.map_comp, e]

instance [Preadditive C] (n : J) :
    (restrictSheaf X n C).Additive where
  map_add := by intros; rfl

variable [Abelian C] [HasLimitsOfSize.{u, u + 1} C] [HasColimitsOfSize.{u, u + 1} C]
  [HasSheafify (etaleTopology X) C]

/-- A sequence of abelian sheaves is exact if and only if each of the
corresponding sequences on the ordinary small étale sites is exact. -/
theorem exact_iff_restrict (S : ShortComplex (Sheaf (etaleTopology X) C)) :
    S.Exact ↔ ∀ n, (S.map (restrictSheaf X n C)).Exact := by
  refine ⟨fun h n ↦ h.map _, fun h ↦ ?_⟩
  apply S.exact_iff_isZero_homology.mpr
  apply isZero_of_restrict
  intro n
  exact ((ShortComplex.exact_iff_isZero_homology _).mp (h n)).of_iso
    (S.mapHomologyIso (restrictSheaf X n C)).symm

/-- The same restriction test detects short exact sequences. -/
theorem shortExact_iff_restrict (S : ShortComplex (Sheaf (etaleTopology X) C)) :
    S.ShortExact ↔ ∀ n, (S.map (restrictSheaf X n C)).ShortExact := by
  constructor
  · intro h n
    have : Mono S.f := h.mono_f
    have : Epi S.g := h.epi_g
    exact h.map _
  intro h
  exact ShortComplex.ShortExact.mk' ((exact_iff_restrict S).mpr fun n ↦ (h n).exact)
    (mono_of_restrict S.f fun n ↦ (h n).mono_f) (epi_of_restrict S.g fun n ↦ (h n).epi_g)

end EtaleHomotopy
