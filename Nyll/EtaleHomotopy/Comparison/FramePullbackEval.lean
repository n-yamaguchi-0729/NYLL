/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FramePullback

/-!
# Evaluations under inverse image

The unit of inverse image sends sections to sections with the same
coordinates on corresponding components. For the reduction to connected
test objects, use that the component cover remains a cover under base change.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {X Y : SimplicialObject Scheme.{u}} (f : Y ⟶ X)

/-- Every component of a pulled back open is reached by pulling back a
connected component of the original open. -/
theorem SiteMap.exists_partLift [LocallyNoetherianLevels X] (V : EtaleOpen X)
    (x : ConnectedComponents (SiteMap.obj f V).left) :
    ∃ (y : ConnectedComponents V.left)
      (z : ConnectedComponents (SiteMap.obj f (V.part y)).left),
      schemeComponents.map (SiteMap.map f (V.partι y)).left z = x := by
  have h := (CoverPreserving.of_isContinuous (siteMap f)
    (etaleTopology X) (etaleTopology Y)).cover_preserve V.partι_cover
  rw [Sieve.functorPushforward_ofArrows] at h
  obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe x
  obtain ⟨W, i, hi, w, rfl⟩ := h t
  obtain ⟨y, j, hj⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hi
  refine ⟨y, ConnectedComponents.mk (j.left w), ?_⟩
  exact congrArg (fun g ↦ ConnectedComponents.mk (g.left w)) hj.symm

namespace EtaleFrame

variable {C : Type*} [Category* C] {A : C} {W V : EtaleOpen X}
  {F : (EtaleOpen X)ᵒᵖ ⥤ C} {G : (EtaleOpen Y)ᵒᵖ ⥤ C}
  (e : EtaleFrame F W A) (d : EtaleFrame G (SiteMap.obj f W) A)
  (η : F ⟶ (siteMap f).op ⋙ G)
  (h : d.const (𝟙 _) = e.const (𝟙 _) ≫ η.app (op W))

include h

@[reassoc]
theorem const_siteUnit (p : V ⟶ W) :
    e.const p ≫ η.app (op V) = d.const (SiteMap.map f p) := by
  erw [← e.const_map, ← d.const_map, h, Category.assoc, Category.assoc, η.naturality]
  rfl

theorem eval_siteUnit_connected (p : V ⟶ W) [ConnectedSpace V.left]
    (x : ConnectedComponents (SiteMap.obj f V).left) :
    η.app (op V) ≫ d.eval (SiteMap.map f p) x =
      e.eval p (schemeComponents.map (SiteMap.fst f V) x) := by
  apply (cancel_epi (e.connectedEvalIso p).inv).mp
  change e.const p ≫ _ ≫ _ = e.const p ≫ _
  erw [const_siteUnit_assoc f e d η h, d.const_eval, e.const_eval]

variable [LocallyNoetherianLevels X]

/-- The image of a section has the original value on each component. -/
@[reassoc]
theorem eval_siteUnit (p : V ⟶ W) (x : ConnectedComponents (SiteMap.obj f V).left) :
    η.app (op V) ≫ d.eval (SiteMap.map f p) x =
      e.eval p (schemeComponents.map (SiteMap.fst f V) x) := by
  obtain ⟨y, z, rfl⟩ := SiteMap.exists_partLift f V x
  let i := V.partι y
  have a := d.naturality (SiteMap.map f i) (SiteMap.map f p) z
  rw [← SiteMap.map_comp] at a
  erw [← a, ← η.naturality_assoc i.op, eval_siteUnit_connected f e d η h,
    e.naturality]
  refine congrArg (e.eval p) ?_
  exact ConcreteCategory.congr_hom
    (((schemeComponents.map_comp _ _).symm.trans
      (congrArg (schemeComponents.map) (SiteMap.map_fst f i).symm)).trans
        (schemeComponents.map_comp _ _)) z

/-- The coordinate formula after any further restriction on the new site. -/
@[reassoc]
theorem eval_siteUnit_restrict (p : V ⟶ W) {T : EtaleOpen Y}
    (g : T ⟶ SiteMap.obj f V) (x : ConnectedComponents T.left) :
    η.app (op V) ≫ G.map g.op ≫ d.eval (g ≫ SiteMap.map f p) x =
      e.eval p (schemeComponents.map (g.left ≫ SiteMap.fst f V) x) := by
  exact ((congrArg (η.app (op V) ≫ ·) (d.naturality g (SiteMap.map f p) x)).trans
    (eval_siteUnit f e d η h p (schemeComponents.map g.left x))).trans
      (congrArg (e.eval p) (ConcreteCategory.congr_hom
        (schemeComponents.map_comp g.left (SiteMap.fst f V)).symm x))

end EtaleFrame

end EtaleHomotopy
