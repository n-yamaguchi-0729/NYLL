/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Homotopy
public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Trace

/-!
# Relative homotopy under a common boundary deformation

When the two end fillings are relatively homotopic, concatenate this
homotopy with the two deformations in opposite directions. The boundary
trace cancels. Endpoint adjustment then gives a relative homotopy of
the initial fillings.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Difference

open Cell CW

private theorem rectify {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (hp : LiftsPaths p) {a b c d : X} (P : Path a c) (Q : Path b d)
    (R : Path c d) (h : ∀ t, p (P t) = p (Q t)) (k : ∀ t, p (R t) = p c) :
    ∃ T : Path a b, ∀ t, p (T t) = p a := by
  let L := P.map p.continuous
  have h₁ : PathMatch (R.map p.continuous) (Path.refl (p c)) := PathMatch.of_pointwise k
  have h₂ : PathMatch (Q.symm.map p.continuous) L.symm :=
    PathMatch.of_pointwise (fun t ↦ (h (σ t)).symm)
  have h₃ : PathMatch L L := PathMatch.of_pointwise (fun _ ↦ rfl)
  let W := P.trans (R.trans Q.symm)
  have hw : PathMatch (W.map p.continuous) (Path.refl (p a)) := by
    unfold W
    rw [Path.map_trans, Path.map_trans]
    refine (h₃.concat (h₁.concat h₂)).trans ?_
    exact ⟨rfl, rfl, ((Path.Homotopic.refl L).hcomp (Path.Homotopic.refl_trans L.symm)).trans
      (Path.Homotopic.trans_symm L)⟩
  obtain ⟨_, _, he⟩ := hw
  obtain ⟨T, hT⟩ := hp.adjust W _ he
  exact ⟨T, fun t ↦ congrArg (fun q : Path (p a) (p b) ↦ q t) hT⟩

variable {n : ℕ} {Z : TopCat.{u}} {g h g' h' : ambient n ⟶ Z}

/-- Pull a relative homotopy back through a matched pair of deformations. -/
theorem relative_of_deformation (H : g.hom.Homotopy g'.hom) (K : h.hom.Homotopy h'.hom)
    (w : ∀ t b, H (t, inclusion n b) = K (t, inclusion n b))
    (e : g'.hom.HomotopicRel h'.hom (Set.range (inclusion n))) :
    g.hom.HomotopicRel h.hom (Set.range (inclusion n)) := by
  obtain ⟨J⟩ := e
  obtain ⟨T, hT⟩ := rectify (CW.restriction (∂Δ[n]).ι Z) (CW.path H) (CW.path K)
    (CW.path J.toHomotopy) (fun t ↦ ContinuousMap.ext (w t))
    (fun t ↦ ContinuousMap.ext fun b ↦ J.eq_fst t (Set.mem_range_self b))
  refine ⟨⟨CW.homotopy T, ?_⟩⟩
  rintro t _ ⟨b, rfl⟩
  exact DFunLike.congr_fun (hT t) b

end EtaleHomotopy.Difference
