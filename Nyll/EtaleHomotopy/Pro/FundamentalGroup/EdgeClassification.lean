/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeRepresentation

/-!
# Classification of pointed edge cocycles

For a connected simplicial set with base vertex, restriction from the
fundamental groupoid to loops at that vertex is an equivalence. Full
faithfulness gives the criterion for pointed gauge equivalence. To
realize a given homomorphism exactly, the isomorphism at the base
vertex determines a conjugation of the chosen extension.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SSet.FundamentalGroupoid
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle

variable {G : Type v} [Group G] {X : SSet.{u}} (c d : EdgeCocycle G X) (x : X _⦋0⦌)

/-- A pointed gauge is a natural transformation equal to the identity
at the chosen vertex. -/
theorem gauge_iff :
    c.Gauge d x ↔ ∃ η : c.monodromy ⟶ d.monodromy, (η.app (.mk x) : G) = 1 := by
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨SSet.FundamentalGroupoid.natTransMk (fun y ↦ a y) ?_, ha⟩
    intro y z e
    rw [monodromy_homMk, monodromy_homMk]
    have he := h e.edge
    rw [e.src_eq, e.tgt_eq] at he
    exact he.symm
  · rintro ⟨η, hη⟩
    refine ⟨fun y ↦ η.app (.mk y), hη, fun e ↦ ?_⟩
    have he := η.naturality (homMk (SSet.Edge.mk' e))
    rw [monodromy_homMk, monodromy_homMk] at he
    exact he.symm

/-- A pointed gauge does not change transport on based loops. -/
theorem representation_eq (h : c.Gauge d x) : c.representation x = d.representation x := by
  obtain ⟨η, hη⟩ := (c.gauge_iff d x).mp h
  refine MonoidHom.ext fun γ ↦ ?_
  have he : (η.app (.mk x) : G) * c.representation x γ =
      d.representation x γ * (η.app (.mk x) : G) := η.naturality γ.asIso.hom
  rwa [hη, one_mul, mul_one] at he

variable [X.IsPreconnected]

/-- Equality of based representations is equivalent to pointed gauge equivalence. -/
theorem representation_eq_iff :
    c.representation x = d.representation x ↔ c.Gauge d x := by
  refine ⟨fun h ↦ (c.gauge_iff d x).mpr ?_, c.representation_eq d x⟩
  let E := (includeBaseVertex x).asEquivalence.symm.congrLeft (E := SingleObj G)
  let η : E.functor.obj c.monodromy ⟶ E.functor.obj d.monodromy :=
    SingleObj.natTrans (1 : G) (fun γ ↦ by
      change 1 * c.representation x γ = d.representation x γ * 1
      rw [one_mul, mul_one, h])
  exact ⟨E.functor.preimage η, NatTrans.congr_app (E.functor.map_preimage η) (SingleObj.star _)⟩

/-- Every homomorphism from the fundamental group comes from a pointed cocycle. -/
theorem representation_surjective :
    Function.Surjective (fun c : EdgeCocycle G X ↦ c.representation x) := by
  intro ρ
  let E := (includeBaseVertex x).asEquivalence.symm.congrLeft (E := SingleObj G)
  let R := SingleObj.mapHom _ _ ρ
  let F := E.inverse.obj R
  let η := (E.counitIso.app R).hom
  let a : G := η.app (SingleObj.star _)
  let L := F ⋙ SingleObj.mapHom _ _ (MulAut.conj a).toMonoidHom
  refine ⟨ofMonodromy L, MonoidHom.ext fun γ ↦ ?_⟩
  have h : a * (F.map γ.asIso.hom : G) = ρ γ * a :=
    η.naturality (X := SingleObj.star _) (Y := SingleObj.star _) γ
  rw [representation_apply, monodromy_ofMonodromy]
  change a * (F.map γ.asIso.hom : G) * a⁻¹ = ρ γ
  rw [h, mul_inv_cancel_right]

end EtaleHomotopy.EdgeCocycle
