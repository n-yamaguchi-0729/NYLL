/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.ComponentOpen

/-!
# Sheaf sections as products over connected components

The sheaf condition on a disjoint cover by component opens has no
compatibility conditions. This gives a product cone in the coefficient
category, including for sheaves of sets and of groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.EtaleOpen

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  {C : Type*} [Category* C] (F : Sheaf (etaleTopology X) C) (V : EtaleOpen X)

theorem part_family_compatible {E : C}
    (b : ∀ x, E ⟶ F.obj.obj (op (V.part x))) {T : EtaleOpen X}
    {x y : ConnectedComponents V.left} (g : T ⟶ V.part x) (h : T ⟶ V.part y)
    (w : g ≫ V.partι x = h ≫ V.partι y) :
    b x ≫ F.obj.map g.op = b y ≫ F.obj.map h.op := by
  by_cases e : x = y
  · subst y
    rw [(cancel_mono (V.partι x)).mp w]
  · have hc : ⊥ ∈ etaleTopology X T := by
      intro t
      have a := congrArg (fun f : T ⟶ V ↦ ConnectedComponents.mk (f.left t)) w
      exact (e (((V.component_partι x (g.left t)).symm.trans a).trans
        (V.component_partι y (h.left t)))).elim
    exact (F.isTerminalOfBotCover T hc).hom_ext _ _

/-- Sections on a disjoint union are the product of sections on its
connected components, with arbitrary isomorphisms on the factors. -/
def partFanIsLimit {A : ConnectedComponents V.left → C}
    (e : ∀ x, F.obj.obj (op (V.part x)) ≅ A x) :
    IsLimit (Fan.mk (F.obj.obj (op V)) (fun x ↦ F.obj.map (V.partι x).op ≫ (e x).hom)) := by
  let b (s : Fan A) (x : ConnectedComponents V.left) := s.proj x ≫ (e x).inv
  refine Fan.IsLimit.mk _
    (fun s ↦ F.property.amalgamateOfArrows V.partι V.partι_cover (b s)
      (fun _ _ _ g h w ↦ part_family_compatible F V (b s) g h w)) ?_ ?_
  · intro s x
    change _ ≫ F.obj.map (V.partι x).op ≫ (e x).hom = s.proj x
    rw [← Category.assoc, Presheaf.IsSheaf.amalgamateOfArrows_map]
    dsimp only [b]
    rw [Category.assoc, (e x).inv_hom_id, Category.comp_id]
  · intro s m hm
    refine F.property.hom_ext_ofArrows V.partι V.partι_cover fun x ↦ ?_
    rw [Presheaf.IsSheaf.amalgamateOfArrows_map]
    apply (cancel_mono (e x).hom).mp
    change (_ ≫ _) ≫ _ = (s.proj x ≫ (e x).inv) ≫ (e x).hom
    rw [Category.assoc, Category.assoc, (e x).inv_hom_id, Category.comp_id]
    exact hm x

end EtaleHomotopy.EtaleOpen
