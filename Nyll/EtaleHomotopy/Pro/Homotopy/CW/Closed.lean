/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Separation
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Compact

/-!
# Realized subcomplexes and compactness

A monomorphism of simplicial sets realizes to a closed embedding.
The realization of any simplicial set is T₁. Consequently compact
subsets of the realization of an increasing union of simplicial
subsets are contained in a single stage.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy.CW

open Cell

variable {X Y : SSet.{u}}

/-- Realization sends monomorphisms to closed embeddings. -/
theorem closed (i : X ⟶ Y) [Mono i] : IsClosedEmbedding (SSet.toTop.map i) := by
  let c := relativeCellComplexOfMono i
  have hs (n : ℕ) :
      IsClosedEmbedding ((c.F ⋙ SSet.toTop).map (homOfLE (Nat.le_succ n))) :=
    Excision.Space.isClosedEmbedding ((relativeCellComplexOfMono.isPushout i n).flip.map
      SSet.toTop) (copiesNeighborhood (relativeCellComplexOfMono.Cell i n) (∂Δ[n]).ι
        (neighborhoodDeformation n)).closed
  have he := Sequential.ι_closed (isColimitOfPreserves SSet.toTop c.isColimit) hs ⊥
  have h : IsClosedEmbedding (SSet.toTop.map c.isoBot.inv) :=
    (TopCat.homeoOfIso (SSet.toTop.mapIso c.isoBot.symm)).isClosedEmbedding
  have e : SSet.toTop.map c.isoBot.inv ≫ SSet.toTop.map (c.incl.app ⊥) =
      SSet.toTop.map i := (SSet.toTop.map_comp _ _).symm.trans (SSet.toTop.congr_map c.fac)
  rw [← e]
  exact he.comp h

/-- Every point of a realization is closed. -/
theorem t1 (X : SSet.{u}) : T1Space |X| := by
  refine ⟨fun p ↦ ?_⟩
  let c := relativeCellComplex X
  let d := SSet.toTop.mapCocone (Cocone.mk X c.incl)
  have hc : IsColimit d := isColimitOfPreserves SSet.toTop c.isColimit
  apply (TopCat.isClosed_iff_of_isColimit d hc {p}).mpr
  intro n
  have : T1Space ((c.F ⋙ SSet.toTop).obj n) := stage_t1 X n
  have hi := Sequential.ι_injective hc (step_closed X) n
  exact (Set.subsingleton_singleton.preimage hi).isClosed

/-- The canonical cocone of an increasing family of subcomplexes. -/
def unionCocone (F : ℕ → X.Subcomplex) (hF : Monotone F) :
    Cocone (hF.functor ⋙ Subcomplex.toSSetFunctor) where
  pt := X
  ι.app n := (F n).ι

/-- Realization of a countable increasing union of subcomplexes is a
sequential colimit. -/
def unionIsColimit (F : ℕ → X.Subcomplex) (hF : Monotone F) (h : ⨆ n, F n = ⊤) :
    IsColimit (SSet.toTop.mapCocone (unionCocone F hF)) :=
  isColimitOfPreserves SSet.toTop
    (IsColimit.ofIsoColimit (isColimitOfPreserves Subcomplex.toSSetFunctor
      (CompleteLattice.colimitCocone hF.functor).isColimit)
        (Cocone.ext (Subcomplex.eqToIso h ≪≫ Subcomplex.topIso X)))

/-- Compact subsets lie in a single stage of any countable increasing union. -/
theorem exists_stage (F : ℕ → X.Subcomplex) (hF : Monotone F) (h : ⨆ n, F n = ⊤)
    {S : Set |X|} (hS : IsCompact S) :
    ∃ n, S ⊆ Set.range (SSet.toTop.map (F n).ι) := by
  have : ∀ n, T1Space (((hF.functor ⋙ Subcomplex.toSSetFunctor) ⋙ SSet.toTop).obj n) :=
    fun n ↦ t1 (F n).toSSet
  exact Sequential.exists_stage (unionIsColimit F hF h)
    (fun n ↦ closed (Subcomplex.homOfLE (hF (Nat.le_succ n)))) hS

end EtaleHomotopy.CW
