/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Sheaves.Gluing
import Nyll.SchemeTheory.Modules.LocalMorphisms
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Pullback
import StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.Glueing

/-! # Descent of isomorphisms on a basis of opens

Transport pullback maps to restrictions with the Stacks comparison.
The basis condition checks that the resulting local actions coincide
on overlaps. Glue only the forward map and detect invertibility locally.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ModuleHomGlue

universe u v

namespace AlgebraicGeometry.Scheme.Modules

theorem existsUnique_iso_forall_pullback_mapIso_eq_of_iSup_eq_top
    {X : Scheme.{u}} (M N : X.Modules) {ι : Type v} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (hB : ∀ i j, U i ⊓ U j ≤ ⨆ (k : {k : ι // U k ≤ U i ⊓ U j}), U k.val)
    (e : ∀ i, (pullback (U i).ι).obj M ≅ (pullback (U i).ι).obj N)
    (he : ∀ (i j : ι) (h : U j ≤ U i),
      (pullback (X.homOfLE h)).mapIso (e i) =
        ((pullbackComp (X.homOfLE h) (U i).ι).app M ≪≫
            (pullbackCongr (X.homOfLE_ι h)).app M) ≪≫
          e j ≪≫
          ((pullbackComp (X.homOfLE h) (U i).ι).app N ≪≫
            (pullbackCongr (X.homOfLE_ι h)).app N).symm) :
    ∃! f : M ≅ N, ∀ i, (pullback (U i).ι).mapIso f = e i := by
  let φ (i : ι) := ofPullback (U i).ι (e i).hom
  let act (i : ι) {W : X.Opens} (h : W ≤ U i) :=
    localApp (U i).ι (φ i) (image_preimage_ι h)
  have nested (i j : ι) (h : U j ≤ U i) {W : X.Opens} (a : W ≤ U j) :
      act i (a.trans h) = act j a := by
    refine localApp_ofPullback_eq (U i).ι (X.homOfLE h) (X.homOfLE_ι h)
      (e i).hom (e j).hom ?_ (image_preimage_ι (a.trans h)) (image_preimage_ι a)
    have eq := congrArg Iso.hom (he i j h)
    rw [Functor.mapIso_hom] at eq
    rw [eq]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv,
      Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
  have agree (i j : ι) {W : X.Opens} (a : W ≤ U i) (b : W ≤ U j) :
      act i a = act j b := by
    let K := {k : ι // U k ≤ U i ⊓ U j}
    let V (k : K) := W ⊓ U k.val
    have cov : W ≤ ⨆ k, V k := by
      intro x hx
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (hB i j (show x ∈ U i ⊓ U j from ⟨a hx, b hx⟩))
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hx, hk⟩
    apply ConcreteCategory.hom_ext
    intro x
    refine TopCat.Sheaf.eq_of_locally_eq' (C := Ab) ⟨N.presheaf, N.isSheaf⟩ V W
      (fun _ => homOfLE inf_le_left) cov _ _ ?_
    intro k
    have l : V k ≤ W := inf_le_left
    have r : V k ≤ U k.val := inf_le_right
    have hi := nested i k.val (k.property.trans inf_le_left) r
    have hj := nested j k.val (k.property.trans inf_le_right) r
    exact (localApp_map (U i).ι (φ i) (image_preimage_ι a)
        (image_preimage_ι (l.trans a)) l x).symm.trans
      ((ConcreteCategory.congr_hom (hi.trans hj.symm) _).trans
        (localApp_map (U j).ι (φ j) (image_preimage_ι b)
          (image_preimage_ι (l.trans b)) l x))
  let L (W : X.Opens) (a : ∃ i, W ≤ U i) : Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W) :=
    { toFun := act a.choose a.choose_spec
      map_add' := fun x y => map_add (act a.choose a.choose_spec).hom x y
      map_smul' := localApp_smul (U a.choose).ι (φ a.choose) (image_preimage_ι a.choose_spec) }
  obtain ⟨F, sections, unique⟩ := existsUnique_hom_app_eq_of_iSup_eq_top M N U hU L
    (fun _ W' a l x => by
      let b : ∃ i, W' ≤ U i := a.imp fun _ t => l.trans t
      exact (localApp_map (U a.choose).ι (φ a.choose) (image_preimage_ι a.choose_spec)
        (image_preimage_ι (l.trans a.choose_spec)) l x).symm.trans
          (ConcreteCategory.congr_hom
            (agree a.choose b.choose (l.trans a.choose_spec) b.choose_spec) _))
  have chart (i : ι) : (pullback (U i).ι).map F = (e i).hom := by
    apply pullback_map_eq_of_restrictFunctor_map_eq
    apply hom_ext
    intro V
    let W := (U i).ι ''ᵁ V
    let a : ∃ j, W ≤ U j := ⟨i, (U i).ι_image_le V⟩
    have eq : F.app W = act i ((U i).ι_image_le V) := by
      apply ConcreteCategory.hom_ext
      intro x
      exact (sections W a x).trans
        (ConcreteCategory.congr_hom (agree a.choose i a.choose_spec ((U i).ι_image_le V)) x)
    exact eq.trans (localApp_congr (U i).ι (φ i) (W₂ := V)
      (image_preimage_ι ((U i).ι_image_le V)) rfl)
  have : IsIso F := by
    apply Hom.isIso_of_forall_exists_isIso_pullback_map F
    intro x
    obtain ⟨i, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (hU.ge (show x ∈ (⊤ : X.Opens) from trivial))
    refine ⟨U i, hx, ?_⟩
    rw [chart]
    infer_instance
  refine ⟨asIso F, fun i => Iso.ext (chart i), ?_⟩
  intro G hG
  apply Iso.ext
  apply unique G.hom
  intro W a x
  have eq := congrArg Iso.hom (hG a.choose)
  rw [Functor.mapIso_hom] at eq
  have h := localApp_restrictFunctor_map (U a.choose).ι G.hom (image_preimage_ι a.choose_spec)
  rw [← ofPullback_pullback_map, eq] at h
  exact ConcreteCategory.congr_hom h.symm x

end AlgebraicGeometry.Scheme.Modules

attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add
