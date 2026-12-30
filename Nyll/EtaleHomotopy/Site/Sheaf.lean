/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.LevelCover

/-!
# Étale sheaves are sheaves in each degree

A presheaf on the étale category of a diagram is a sheaf if and only if
its restriction to every degree is a sheaf on the usual small étale
site. This proves the levelwise sheaf criterion in Friedlander, *Étale
Homotopy of Simplicial Schemes*, Definition 2.1. The result allows
values in an arbitrary category.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J]

variable {X : J ⥤ Scheme.{u}}

/-- The sheaf condition for a sieve in a level agrees with the condition
for its image sieve in the entire category. -/
theorem isSheafFor_level_iff (F : (EtaleOpen X)ᵒᵖ ⥤ Type*)
    {n : J} {U : (X.obj n).Etale} (S : Sieve U) :
    Presieve.IsSheafFor ((levelInclusion X n).op ⋙ F) S.arrows ↔
      Presieve.IsSheafFor F (S.functorPushforward (levelInclusion X n)).arrows := by
  rw [Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks,
    Presieve.isSheafFor_iff_generate, Sieve.generate_map_eq_functorPushforward,
    Sieve.generate_sieve]

/-- The criterion for set-valued presheaves, in terms of compatible families
and their amalgamations. -/
theorem isSheaf_of_types_iff_level (F : (EtaleOpen X)ᵒᵖ ⥤ Type*) :
    Presieve.IsSheaf (etaleTopology X) F ↔ ∀ n : J,
      Presieve.IsSheaf (X.obj n).smallEtaleTopology ((levelInclusion X n).op ⋙ F) := by
  constructor
  · intro h n U S hS
    exact (isSheafFor_level_iff F S).mpr (h _ ((levelInclusion_cover_iff S).mpr hS))
  intro h
  have hsep {U : EtaleOpen X} (R : Sieve U) (hR : R ∈ etaleTopology X U) :
      Presieve.IsSeparatedFor F R.arrows := by
    intro x a b ha hb
    have hc := (mem_etaleTopology_iff_level (X := X) (n := U.level) (U := U.obj) R).mp hR
    apply (h U.level _ hc).isSeparatedFor.ext
    intro V f hf
    exact (ha ((levelInclusion X U.level).map f) hf).trans
      (hb ((levelInclusion X U.level).map f) hf).symm
  intro U R hR
  let i := levelInclusion X U.level
  let S := R.functorPullback (X := U.obj) i
  have hc : S ∈ (X.obj U.level).smallEtaleTopology U.obj :=
    (mem_etaleTopology_iff_level (X := X) (n := U.level) (U := U.obj) R).mp hR
  have hs := (isSheafFor_level_iff F S).mp (h _ _ hc)
  have hle : S.functorPushforward i ≤ R := (Sieve.functor_galoisConnection i U.obj).l_u_le R
  apply Presieve.isSheafFor_subsieve_aux F hle hs
  intro V f _
  exact hsep _ ((etaleTopology X).pullback_stable f ((levelInclusion_cover_iff S).mpr hc))

/-- A presheaf is an étale sheaf on a diagram of schemes precisely when
each of its restrictions is an ordinary small étale sheaf. -/
theorem isSheaf_iff_level {C : Type*} [Category* C] (F : (EtaleOpen X)ᵒᵖ ⥤ C) :
    Presheaf.IsSheaf (etaleTopology X) F ↔ ∀ n : J,
      Presheaf.IsSheaf (X.obj n).smallEtaleTopology ((levelInclusion X n).op ⋙ F) := by
  constructor
  · intro h n A
    exact (isSheaf_of_types_iff_level _).mp (h A) n
  intro h A
  exact (isSheaf_of_types_iff_level _).mpr fun n ↦ h n A

instance (n : J) :
    (levelInclusion X n).IsContinuous (X.obj n).smallEtaleTopology (etaleTopology X) where
  op_comp_isSheaf_of_types F :=
    (isSheaf_of_types_iff_level F.obj).mp
      ((isSheaf_iff_isSheaf_of_type _ _).mp F.property) n

/-- Restriction to the ordinary small étale site at a fixed level. -/
abbrev restrictSheaf (X : J ⥤ Scheme.{u}) (n : J)
    (C : Type*) [Category* C] :
    Sheaf (etaleTopology X) C ⥤ Sheaf (X.obj n).smallEtaleTopology C :=
  (levelInclusion X n).sheafPushforwardContinuous C _ _

end EtaleHomotopy
