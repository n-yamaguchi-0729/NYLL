/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.SliceKan
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Local equivalences out of a constant presheaf

A cone on a diagram can be recovered from its restriction along an
initial functor. This lets the universal property of a left Kan extension
transport a local equivalence out of a constant presheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace EtaleHomotopy.SliceNeighborhood

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]

/-- Cones with a fixed vertex restrict bijectively along an initial functor. -/
theorem restrict_cone_bijective (F : C ⥤ D) [F.Initial] (G : D ⥤ A) (B : A) :
    Function.Bijective (fun t : (Functor.const D).obj B ⟶ G ↦ Functor.whiskerLeft F t) := by
  constructor
  · intro a b h
    let c : Cone G := ⟨B, a⟩
    let d : Cone G := ⟨B, b⟩
    refine NatTrans.ext (funext fun i ↦ ?_)
    let g := Functor.Initial.homToLift F i
    exact (c.w g).symm.trans ((congrArg (· ≫ G.map g)
      (NatTrans.congr_app h (Functor.Initial.lift F i))).trans (d.w g))
  · intro a
    let c : Cone (F ⋙ G) := ⟨B, a⟩
    exact ⟨(Functor.Initial.extendCone.obj c).π, NatTrans.ext (funext fun i ↦
      Functor.Initial.limit_cone_comp_aux c i)⟩

/-- A local equivalence out of a constant presheaf transports along a flat
continuous functor by left Kan extension. -/
theorem W_const_of_kan (F : C ⥤ D) [RepresentablyFlat F]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} [F.IsContinuous J K]
    {H : Cᵒᵖ ⥤ A} {G : Dᵒᵖ ⥤ A} (u : H ⟶ F.op ⋙ G) [G.IsLeftKanExtension u]
    {B : A} (c : (Functor.const _).obj B ⟶ H)
    (d : (Functor.const _).obj B ⟶ G) (hc : J.W c)
    (h : Functor.whiskerLeft F.op d = c ≫ u) : K.W d := by
  intro Q hQ
  have := final_of_representablyFlat F
  have r := restrict_cone_bijective F.op Q B
  let e := G.homEquivOfIsLeftKanExtension u Q
  have h' : Function.Bijective (fun m : G ⟶ Q ↦ c ≫ e m) :=
    (hc _ (F.op_comp_isSheaf_of_isSheaf _ _ _ hQ)).comp e.bijective
  apply (r.of_comp_iff' _).mp
  refine (congrArg Function.Bijective (show (fun m : G ⟶ Q ↦
    Functor.whiskerLeft F.op (d ≫ m)) = (fun m ↦ c ≫ e m) from ?_)).mpr h'
  funext m
  exact (Functor.whiskerLeft_comp F.op d m).trans
    ((congrArg (· ≫ Functor.whiskerLeft F.op m) h).trans (Category.assoc _ _ _))

end EtaleHomotopy.SliceNeighborhood
