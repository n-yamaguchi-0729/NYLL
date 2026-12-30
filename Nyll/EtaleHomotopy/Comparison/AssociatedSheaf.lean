/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.LabelSheaf
public import Nyll.EtaleHomotopy.Fibration.Pointed
public import Nyll.EtaleHomotopy.Site.SiteAdjunction
public import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# The sheaf associated to a principal fibration

For a principal fibration and an action on a set, take
the direct image of the sheaf of labels on its total space and impose
the equivariance condition. The condition can be checked locally, so
this is a subsheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.PrincipalFibration

variable {X : SimplicialObject Scheme.{u}} {G : Type u} [Group G]
  (P : PrincipalFibration G X) {S : Type u} (ρ : G →* Aut S)

namespace Associated

/-- The total space above a test open. -/
abbrev domain (V : EtaleOpen X) := (SiteMap.obj P.p V).left

/-- Projection to the test open. -/
abbrev base (V : EtaleOpen X) : domain P V ⟶ V.left := SiteMap.fst P.p V

/-- Projection to the total space. -/
abbrev lift (V : EtaleOpen X) : domain P V ⟶ P.Y.obj V.level :=
  (SiteMap.obj P.p V).hom

/-- Translation of the total space above a test open. -/
def act (V : EtaleOpen X) (g : G) : domain P V ⟶ domain P V :=
  pullback.lift (base P V) (lift P V ≫ (P.act g).app V.level) (by
    rw [Category.assoc, show (P.act g).app V.level ≫ P.p.app V.level = P.p.app V.level
      from (P.level V.level).over g]
    exact SiteMap.fst_hom P.p V)

@[reassoc]
theorem act_base (V : EtaleOpen X) (g : G) :
    act P V g ≫ base P V = base P V := pullback.lift_fst _ _ _

@[reassoc]
theorem act_lift (V : EtaleOpen X) (g : G) :
    act P V g ≫ lift P V = lift P V ≫ (P.act g).app V.level := pullback.lift_snd _ _ _

variable {V W : EtaleOpen X}

theorem act_map (f : V ⟶ W) (g : G) :
    act P V g ≫ (SiteMap.map P.p f).left = (SiteMap.map P.p f).left ≫ act P W g := by
  apply SiteMap.hom_ext P.p
  · change _ ≫ base P W = _ ≫ base P W
    rw [Category.assoc, Category.assoc, act_base, SiteMap.map_fst, act_base_assoc]
  · change _ ≫ lift P W = _ ≫ lift P W
    rw [Category.assoc, Category.assoc, act_lift, SiteMap.map_snd, act_lift_assoc,
      SiteMap.map_snd_assoc, (P.act g).naturality]

/-- The inverse action on values is the convention for a right torsor. -/
def Equivariant (b : Labels (domain P V) S) : Prop :=
  ∀ (g : G) (z : domain P V), b (act P V g z) = (ρ g).asIso.inv (b z)

theorem Equivariant.pull {b : Labels (domain P W) S} (h : Equivariant P ρ b) (f : V ⟶ W) :
    Equivariant P ρ (Labels.pull (SiteMap.map P.p f).left b) := by
  intro g z
  rw [Labels.pull_apply, Labels.pull_apply, ← Scheme.Hom.comp_apply, act_map,
    Scheme.Hom.comp_apply, h]

/-- Labels on the total space constrained by equivariance. -/
def equivariantLabels :
    Subfunctor ((sitePushforward P.p (Type (u + 1))).obj (labelSheaf P.Y S)).obj where
  obj V := {b | Equivariant P ρ (V := V.unop) b.down}
  map f _ h := Equivariant.pull P ρ h f.unop

/-- A point of the pulled-back total space lifts along an étale cover
as soon as the underlying point of the open does. -/
theorem exists_over {T : (X.obj W.level).Etale} (p : T ⟶ W.obj)
    (z : domain P W) {v : T.left} (hv : p.left v = base P W z) :
    ∃ t, (SiteMap.map P.p ((levelInclusion X W.level).map p)).left t = z := by
  obtain ⟨m, _, hm⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := p.left) (g := base P W) v z hv
  let k := pullback.fst p.left (base P W)
  let l := pullback.snd p.left (base P W)
  let f := (levelInclusion X W.level).map p
  have hb : k ≫ T.hom = (l ≫ lift P W) ≫ P.p.app W.level := by
    have hw : p.left ≫ W.hom = T.hom := p.w
    erw [← hw, ← Category.assoc, pullback.condition, Category.assoc, SiteMap.fst_hom,
      Category.assoc]
  let t := pullback.lift k (l ≫ lift P W) hb
  refine ⟨t m, ?_⟩
  have ht : t ≫ (SiteMap.map P.p f).left = l := by
    apply SiteMap.hom_ext P.p
    · erw [Category.assoc, SiteMap.map_fst, ← Category.assoc, pullback.lift_fst]
      exact pullback.condition
    · erw [Category.assoc, SiteMap.map_snd, ← Category.assoc, pullback.lift_snd,
        levelInclusion_map_base, P.Y.map_id, Category.comp_id]
  erw [← Scheme.Hom.comp_apply, ht]
  exact hm

theorem equivariantLabels_isSheaf :
    Presheaf.IsSheaf (etaleTopology X) (equivariantLabels P ρ).toFunctor := by
  rw [isSheaf_iff_isSheaf_of_type]
  apply ((equivariantLabels P ρ).isSheaf_iff ((isSheaf_iff_isSheaf_of_type _ _).mp
    ((sitePushforward P.p (Type (u + 1))).obj (labelSheaf P.Y S)).property)).mpr
  intro V b hb g z
  obtain ⟨T, p, hp, t, ht⟩ := hb (base P V.unop z)
  let f := (levelInclusion X V.unop.level).map p
  obtain ⟨x, hx⟩ := exists_over P (W := V.unop) p z (v := t) ht
  subst z
  have k : Equivariant P ρ (Labels.pull (SiteMap.map P.p f).left b.down) := hp
  rw [← Scheme.Hom.comp_apply, ← act_map, Scheme.Hom.comp_apply]
  exact k g x

end Associated

/-- The sheaf with fiber `S` associated to a principal `G`-fibration and an action. -/
def associatedSheaf : SetSheaf X :=
  ⟨(Associated.equivariantLabels P ρ).toFunctor, Associated.equivariantLabels_isSheaf P ρ⟩

end EtaleHomotopy.PrincipalFibration
