/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Stage
public import Nyll.EtaleHomotopy.Fibration.StageInjective

/-!
# Classification of pointed principal fibrations trivialized at one stage

The first assertion of Friedlander, Proposition 5.6. The diagonal
cocycle of a frame defines a representation. Geometric realization
and the based gauge criterion give the two directions of bijectivity.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {U V : PointedHypercover x}
  [LocallyNoetherianLevels X] [PreconnectedSpace T] [(components.obj X).IsPreconnected]
  (t : T)

namespace PointedFibration

/-- Every representation is the monodromy of a pointed fibration framed over `U`. -/
theorem stageRepresentation_surjective :
    Function.Surjective (stageRepresentation (G := G) (U := U) t) := by
  intro ρ
  have := U.preconnected
  obtain ⟨c, hc⟩ := EdgeCocycle.representation_surjective (X := components.obj U.cover.diagonal)
    (baseVertex (U.stage t)) ρ
  obtain ⟨P, C, hC⟩ := exists_frame_cocycle x U.cover U.lift U.over c
  let D : Framed G U := ⟨P, C⟩
  refine ⟨D.toClass, (stageRepresentation_apply t D).trans ?_⟩
  change C.cocycle.representation _ = _
  rw [hC]
  exact hc

/-- Stage classification by homomorphisms from the fundamental group of the diagonal. -/
def stageEquiv (G : Type u) [Group G] (U : PointedHypercover x) :
    trivialClasses G U ≃ (fundamentalGroup (baseVertex (U.stage t)) →* G) :=
  Equiv.ofBijective (stageRepresentation t)
    ⟨stageRepresentation_injective t, stageRepresentation_surjective t⟩

/-- Refining the cover does not change the pointed class. Its representation
is precomposed with the refinement homomorphism. -/
theorem stageEquiv_refine (φ : V ⟶ U) (q : trivialClasses G U) :
    stageEquiv t G V (Set.inclusion (trivialClasses_mono φ) q) =
      (stageEquiv t G U q).comp (simplicialπ₁.map (PointedHypercover.stageMap t φ)).hom :=
  stageRepresentation_refine t φ q

end PointedFibration

open PointedFibration

/-- Two pointed maps over the same base induce the same homomorphism on
fundamental groups. Apply the classification to the identity representation. -/
theorem PointedHypercover.groupMap_eq (φ ψ : V ⟶ U) :
    simplicialπ₁.map (stageMap t φ) = simplicialπ₁.map (stageMap t ψ) := by
  obtain ⟨q, hq⟩ := (stageEquiv t (fundamentalGroup (baseVertex (U.stage t))) U).surjective
    (MonoidHom.id _)
  have h := (stageEquiv_refine t φ q).symm.trans (stageEquiv_refine t ψ q)
  rw [hq] at h
  exact GrpCat.hom_ext (MonoidHom.ext fun γ ↦ DFunLike.congr_fun h γ)

end EtaleHomotopy
