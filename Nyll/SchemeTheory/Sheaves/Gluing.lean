/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Basic

/-!
# Gluing module homomorphisms from sections on an open cover
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.HomGluing

open CategoryTheory Opposite AlgebraicGeometry

universe u v

theorem _root_.AlgebraicGeometry.Scheme.Modules.existsUnique_hom_app_eq_of_iSup_eq_top
    {X : Scheme.{u}} (M N : X.Modules) {ι : Type v} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (f : ∀ (W : X.Opens), (∃ i, W ≤ U i) → (Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W)))
    (hf : ∀ (W W' : X.Opens) (hW : ∃ i, W ≤ U i) (h : W' ≤ W) (x : Γ(M, W)),
      N.presheaf.map (homOfLE h).op (f W hW x) = f W' (hW.imp fun _ hi => h.trans hi)
        (M.presheaf.map (homOfLE h).op x)) :
    ∃! F : M ⟶ N, ∀ (W : X.Opens) (hW : ∃ i, W ≤ U i) (x : Γ(M, W)), F.app W x = f W hW x := by
  let Cover := Set.range U
  let V : Cover → X.Opens := Subtype.val
  have hV : (⨆ k, V k) = ⊤ := (iSup_range' id U).trans hU
  have hsub (k : Cover) (W : X.Opens) (h : W ≤ V k) : ∃ i, W ≤ U i := by
    obtain ⟨i, hi⟩ := k.property
    exact ⟨i, hi.symm ▸ h⟩
  let g (k : Cover) (W : X.Opens) (h : W ≤ V k) : Γ(M, W) ⟶ Γ(N, W) :=
    AddCommGrpCat.ofHom (f W (hsub k W h)).toAddMonoidHom
  obtain ⟨F, hF, huniq⟩ :=
    Stacks.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_cover_app (M := M) (N := N) hV g
      (fun k W h r x => (f W (hsub k W h)).map_smul r x)
      (fun k W W' hW h x => (hf W W' (hsub k W hW) h x).symm)
      (fun _ _ _ _ _ => rfl)
  refine ⟨F, ?_, ?_⟩
  · intro W hW x
    obtain ⟨i, hi⟩ := hW
    exact congrArg (fun φ : Γ(M, W) ⟶ Γ(N, W) => φ x) (hF ⟨U i, i, rfl⟩ W hi)
  · intro F' hF'
    refine huniq F' fun k W h => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
    exact hF' W (hsub k W h) x
end AlgebraicCurves.Geometry.Sheaves.Proofs.HomGluing
end ProofImplementation
