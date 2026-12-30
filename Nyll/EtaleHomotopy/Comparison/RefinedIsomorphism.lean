/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.LocalCochains

/-!
# Changing the map to a trivializing hypercover

Two refinements to the same hypercover determine canonically isomorphic
systems on their common source. Under the section comparison this
identification acts as the identity.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleFrame

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  {U V : SimplicialHypercover X} {C D : Type*} [Category* C] [Category* D]
  (T : D ⥤ C) [T.Full] [T.Faithful] {F : (EtaleOpen X)ᵒᵖ ⥤ C} {A : D}
  (e : EtaleFrame F U.vertexOpen (T.obj A)) (a b : V ⟶ U)

/-- Identify the two coefficient systems at the source of a pair of refinements. -/
def refinedSystemHom : refinedSystem T e a ⟶ refinedSystem T e b :=
  ObjectProperty.homMk {
    app x := vertexCoordinate V T (e.refineFrame a) (e.refineFrame b) (𝟙 F) x.unop.val
    naturality _ _ f := by
      have h := vertexCoordinate_naturality V T (e.refineFrame a) (e.refineFrame b)
        (𝟙 F) f.unop.hom f.unop.map_val
      rw [frameTransport_refine, frameTransport_refine] at h
      exact h }

theorem refinedSystemHom_comp :
    refinedSystemHom T e a b ≫ refinedSystemHom T e b a = 𝟙 (refinedSystem T e a) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ ?_))
  let i := frameSystemIso V T (e.refineFrame a) (e.refineFrame b) (Iso.refl F)
  exact congrArg (fun f ↦ f.hom.app x) i.hom_inv_id

/-- The change of refinement is invertible. -/
def refinedSystemIso : refinedSystem T e a ≅ refinedSystem T e b where
  hom := refinedSystemHom T e a b
  inv := refinedSystemHom T e b a
  hom_inv_id := refinedSystemHom_comp T e a b
  inv_hom_id := refinedSystemHom_comp T e b a

theorem frameSections_reframe [HasProducts.{u} D] [PreservesLimitsOfSize.{u, u} T]
    (s : SimplexCategory) :
    T.map (LocalSystem.change (refinedSystemHom T e a b) s) ≫
      (frameSections T e b s).hom = (frameSections T e a s).hom := by
  refine frameEval_ext T e b fun x ↦ ?_
  have h := eval_vertexCoordinate V T (e.refineFrame a) (e.refineFrame b) (𝟙 F) x
  rw [NatTrans.id_app, Category.id_comp] at h
  have k : frameEval T e a x ≫ T.map ((refinedSystemHom T e a b).hom.app
      (op ((components.obj V.diagonal).elementsMk _ x))) = frameEval T e b x := h
  erw [Category.assoc, frameSections_hom_eval, ← T.map_comp, LocalSystem.change_eval,
    T.map_comp, ← k, frameSections_hom_eval_assoc]
  rfl

end EtaleHomotopy.EtaleFrame
