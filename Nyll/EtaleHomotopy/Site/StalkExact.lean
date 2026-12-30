/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Nyll.EtaleHomotopy.Site.Stalks

/-!
# Exactness on geometric stalks

Friedlander, *Étale Homotopy of Simplicial Schemes*, Proposition 2.2.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits

variable {X : SimplicialObject Scheme.{u}} {F G : Sheaf (etaleTopology X) Ab.{u + 1}}

instance (a : GeometricPoint X) : a.stalk.Additive :=
  Functor.additive_of_preserves_binary_products a.stalk

/-- Vanishing can be tested on geometric stalks. -/
theorem isZero_of_stalk (h : ∀ a : GeometricPoint X, IsZero (a.stalk.obj F)) : IsZero F := by
  apply (IsZero.iff_id_eq_zero _).mpr
  exact hom_ext_of_stalk fun a ↦ (h a).eq_of_src _ _

/-- Monomorphisms are detected on stalks. -/
theorem mono_of_stalk (f : F ⟶ G) (h : ∀ a : GeometricPoint X, Mono (a.stalk.map f)) :
    Mono f where
  right_cancellation x y e := by
    apply hom_ext_of_stalk
    intro a
    apply (cancel_mono (a.stalk.map f)).mp
    rw [← Functor.map_comp, ← Functor.map_comp, e]

/-- Epimorphisms are detected on stalks. -/
theorem epi_of_stalk (f : F ⟶ G) (h : ∀ a : GeometricPoint X, Epi (a.stalk.map f)) :
    Epi f where
  left_cancellation x y e := by
    apply hom_ext_of_stalk
    intro a
    apply (cancel_epi (a.stalk.map f)).mp
    rw [← Functor.map_comp, ← Functor.map_comp, e]

variable (S : ShortComplex (Sheaf (etaleTopology X) Ab.{u + 1}))

/-- A sequence is exact precisely when all its geometric stalk sequences
are exact. -/
theorem exact_iff_stalk :
    S.Exact ↔ ∀ a : GeometricPoint X, (S.map a.stalk).Exact := by
  refine ⟨fun h a ↦ h.map _, fun h ↦ ?_⟩
  apply S.exact_iff_isZero_homology.mpr
  apply isZero_of_stalk
  intro a
  exact ((ShortComplex.exact_iff_isZero_homology _).mp (h a)).of_iso
    (S.mapHomologyIso a.stalk).symm

/-- Short exactness is equivalent to short exactness on all geometric stalks. -/
theorem shortExact_iff_stalk :
    S.ShortExact ↔ ∀ a : GeometricPoint X, (S.map a.stalk).ShortExact := by
  constructor
  · intro h a
    have : Mono S.f := h.mono_f
    have : Epi S.g := h.epi_g
    exact h.map _
  intro h
  exact ShortComplex.ShortExact.mk' ((exact_iff_stalk S).mpr fun a ↦ (h a).exact)
    (mono_of_stalk S.f fun a ↦ (h a).mono_f) (epi_of_stalk S.g fun a ↦ (h a).epi_g)

end EtaleHomotopy
