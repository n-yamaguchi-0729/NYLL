/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.FullyFaithful
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

/-!
# Pullback of coefficients along homotopic maps

Two simplicially homotopic maps pull a local coefficient system back to
isomorphic systems. The comparison is obtained by transport in the
fundamental groupoid. Compare Friedlander, *Étale Homotopy of Simplicial
Schemes*, p. 48.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A]

variable (L : LocalSystem Y A)

/-- Transport after pullback is transport along the image edge. -/
theorem along_pullback (f : X ⟶ Y) {x y : X _⦋0⦌} (e : X.Edge x y) :
    (L.pullback f).along e = L.along (e.map f) := rfl

/-- Monodromy of the pulled-back system is obtained by precomposition
with the map of fundamental groupoids. -/
noncomputable def monodromyPullbackIso (f : X ⟶ Y) :
    (L.pullback f).monodromy ≅ SSet.mapFundamentalGroupoid f ⋙ L.monodromy :=
  SSet.FundamentalGroupoid.natIsoMk (fun x ↦ Iso.refl (L.fiber (f.app _ x)))
    (fun {_ _} e ↦ by
      erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp,
        monodromy_homMk, Functor.comp_map, SSet.mapFundamentalGroupoid_map_homMk,
        monodromy_homMk]
      rfl)

variable {f g : X ⟶ Y}

/-- The isomorphism induced by a comparison on the fundamental groupoid. -/
noncomputable def pullbackIsoOfMonodromy
    (h : SSet.mapFundamentalGroupoid f ≅ SSet.mapFundamentalGroupoid g) :
    L.pullback f ≅ L.pullback g :=
  (fullyFaithfulMonodromy X A).preimageIso
    (L.monodromyPullbackIso f ≪≫ Functor.isoWhiskerRight h L.monodromy ≪≫
      (L.monodromyPullbackIso g).symm)

/-- Pullback along simplicially homotopic maps gives isomorphic local systems. -/
noncomputable def pullbackIsoOfHomotopy (H : SSet.Homotopy f g) :
    L.pullback f ≅ L.pullback g :=
  L.pullbackIsoOfMonodromy (SSet.congrMapFundamentalGroupoid H)

/-- The same comparison for a combinatorial homotopy. -/
noncomputable def pullbackIsoOfSimplicialObjectHomotopy (H : SimplicialObject.Homotopy f g) :
    L.pullback f ≅ L.pullback g :=
  L.pullbackIsoOfMonodromy (SSet.congrMapFundamentalGroupoid' H)

end EtaleHomotopy.LocalSystem
