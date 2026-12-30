/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.Topology

/-!
# Covering sieves and the ordinary small étale sites

One tests a covering sieve by retaining only the arrows within the level
of its target. Conversely a family from a single level generates a cover
precisely when the corresponding maps of schemes are jointly surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J]

/-- Pointwise covering criterion for an arbitrary sieve on the ordinary
small étale site. -/
theorem mem_smallEtaleTopology_iff {S : Scheme.{u}} {U : S.Etale} (R : Sieve U) :
    R ∈ S.smallEtaleTopology U ↔
      ∀ x : U.left, ∃ (V : S.Etale) (f : V ⟶ U), R f ∧ x ∈ Set.range f.left := by
  conv_lhs => rw [← Sieve.ofArrows_category R, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  rw [Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion]
  constructor
  · intro h x
    obtain ⟨f, hf⟩ := h x
    exact ⟨_, f.obj.hom, f.property, hf⟩
  · intro h x
    obtain ⟨V, f, hf, hx⟩ := h x
    exact ⟨⟨Over.mk f, hf⟩, hx⟩

variable {X : J ⥤ Scheme.{u}} {n : J}
  {U V : (X.obj n).Etale}

/-- The morphisms within one small étale category are exactly the
morphisms between its objects lying over the identity index map. -/
theorem exists_levelInclusion_map_iff
    (f : (levelInclusion X n).obj U ⟶ (levelInclusion X n).obj V) :
    (∃ g : U ⟶ V, (levelInclusion X n).map g = f) ↔ f.base = 𝟙 n := by
  refine ⟨by rintro ⟨g, rfl⟩; rfl, fun h ↦ ?_⟩
  have hw : f.left ≫ V.hom = U.hom := by
    have hf := f.w
    rw [h, X.map_id, Category.comp_id] at hf
    exact hf
  exact ⟨MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤) (A := U) (B := V) f.left hw,
    EtaleOpen.hom_ext h.symm rfl⟩

/-- The image sieve generated in the total category induces the
original sieve at its level. -/
theorem levelInclusion_pullback_pushforward (R : Sieve U) :
    (R.functorPushforward (levelInclusion X n)).functorPullback (levelInclusion X n) = R := by
  apply le_antisymm _ ((Sieve.functor_galoisConnection _ _).le_u_l R)
  rintro W f ⟨Z, g, h, hg, he⟩
  have hb : h.base = 𝟙 n := by
    have hh := congrArg EtaleOpen.Hom.base he
    change 𝟙 n = h.base ≫ 𝟙 n at hh
    exact (Category.comp_id _).symm.trans hh.symm
  obtain ⟨k, rfl⟩ := (exists_levelInclusion_map_iff h).mpr hb
  rw [← Functor.map_comp] at he
  rw [(levelInclusion X n).map_injective he]
  exact R.downward_closed hg k

/-- The étale covering condition is the ordinary small étale condition
on the vertical part of the sieve. -/
theorem mem_etaleTopology_iff_level (R : Sieve ((levelInclusion X n).obj U)) :
    R ∈ etaleTopology X _ ↔
      R.functorPullback (levelInclusion X n) ∈ (X.obj n).smallEtaleTopology U :=
  (mem_smallEtaleTopology_iff (R.functorPullback (levelInclusion X n))).symm

/-- The inclusion of a level preserves and detects covering sieves. -/
theorem levelInclusion_cover_iff (R : Sieve U) :
    R.functorPushforward (levelInclusion X n) ∈ etaleTopology X _ ↔
      R ∈ (X.obj n).smallEtaleTopology U := by
  rw [mem_etaleTopology_iff_level, levelInclusion_pullback_pushforward]

/-- A vertical family covers precisely when the underlying étale maps
of schemes are jointly surjective. -/
theorem ofArrows_mem_etaleTopology_iff {ι : Type*}
    {V : ι → (X.obj n).Etale} (f : ∀ i, V i ⟶ U) :
    Sieve.ofArrows _ (fun i ↦ (levelInclusion X n).map (f i)) ∈ etaleTopology X _ ↔
      ⋃ i, Set.range (f i).left = Set.univ := by
  rw [← Sieve.functorPushforward_ofArrows, levelInclusion_cover_iff,
    Scheme.ofArrows_mem_smallEtaleTopology_iff]

end EtaleHomotopy
