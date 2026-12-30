/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PulledSpace
public import Nyll.EtaleHomotopy.Fibration.Restriction

/-!
# Base change of principal fibrations

The levelwise pullback has a compatible action by right translations.
The cartesian squares for its simplicial operators follow from the
cartesian squares of the original structure map.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open RightSpace

variable {G : Type u} [Group G] {X Y : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {m n k : SimplexCategoryᵒᵖ}

theorem RightSpace.pulled_principal {S : Scheme.{u}} (P : RightSpace G S) (f : T ⟶ S)
    (h : P.IsPrincipal) : (P.pulled f).IsPrincipal := by
  obtain ⟨U, g, he, hs, s, ht⟩ := h
  have hp : P.IsPrincipal := ⟨U, g, he, hs, s, ht⟩
  refine ⟨_, pullback.fst f g, inferInstance, inferInstance, _,
    P.pulled_trivializes f hp _ (pullback.snd f g ≫ s) ?_⟩
  rw [Category.assoc, ht.over, pullback.condition]

namespace PrincipalFibration

variable (P : PrincipalFibration G Y) (f : X ⟶ Y)

/-- The degreewise pullback of the underlying action. -/
abbrev baseLevel (n : SimplexCategoryᵒᵖ) : RightSpace G (X.obj n) :=
  (P.level n).pulled (f.app n)

/-- Projection from the pulled back space to the original one in degree `n`. -/
abbrev project (n : SimplexCategoryᵒᵖ) : (P.baseLevel f n).Y ⟶ P.Y.obj n :=
  (P.level n).down (f.app n)

@[reassoc]
theorem project_over (n : SimplexCategoryᵒᵖ) :
    P.project f n ≫ P.p.app n = (P.baseLevel f n).p ≫ f.app n :=
  (P.level n).down_over _

@[reassoc]
theorem project_equivariant (n : SimplexCategoryᵒᵖ) (g : G) :
    (P.baseLevel f n).act g ≫ P.project f n = P.project f n ≫ (P.act g).app n :=
  (P.level n).pulledAct_snd _ _

theorem baseLevel_ext {s t : T ⟶ (P.baseLevel f n).Y}
    (hp : s ≫ (P.baseLevel f n).p = t ≫ (P.baseLevel f n).p)
    (hq : s ≫ P.project f n = t ≫ P.project f n) : s = t :=
  (P.level n).pulled_ext (f.app n) hp hq

/-- The simplicial operators induced by base change. -/
def baseMap (a : m ⟶ n) : (P.baseLevel f m).Y ⟶ (P.baseLevel f n).Y :=
  (P.level n).lift (f.app n) ((P.baseLevel f m).p ≫ X.map a) (P.project f m ≫ P.Y.map a)
    (by
      change _ = (P.project f m ≫ P.Y.map a) ≫ P.p.app n
      rw [Category.assoc, f.naturality, Category.assoc, P.p.naturality, project_over_assoc])

@[reassoc]
theorem baseMap_over (a : m ⟶ n) :
    P.baseMap f a ≫ (P.baseLevel f n).p = (P.baseLevel f m).p ≫ X.map a :=
  (P.level n).lift_over _ _ _ _

@[reassoc]
theorem baseMap_project (a : m ⟶ n) :
    P.baseMap f a ≫ P.project f n = P.project f m ≫ P.Y.map a :=
  (P.level n).lift_down _ _ _ _

theorem baseMap_id (n : SimplexCategoryᵒᵖ) : P.baseMap f (𝟙 n) = 𝟙 _ := by
  apply baseLevel_ext
  · rw [baseMap_over, X.map_id, Category.comp_id, Category.id_comp]
  · rw [baseMap_project, P.Y.map_id, Category.comp_id, Category.id_comp]

theorem baseMap_comp (a : m ⟶ n) (b : n ⟶ k) :
    P.baseMap f (a ≫ b) = P.baseMap f a ≫ P.baseMap f b := by
  apply baseLevel_ext
  · rw [baseMap_over, X.map_comp, Category.assoc, baseMap_over, baseMap_over_assoc]
  · rw [baseMap_project, P.Y.map_comp, Category.assoc, baseMap_project, baseMap_project_assoc]

theorem baseMap_equivariant (a : m ⟶ n) (g : G) :
    P.baseMap f a ≫ (P.baseLevel f n).act g = (P.baseLevel f m).act g ≫ P.baseMap f a := by
  apply baseLevel_ext
  · rw [Category.assoc, RightSpace.over, Category.assoc, baseMap_over, RightSpace.over_assoc]
  · rw [Category.assoc, project_equivariant, baseMap_project_assoc, (P.act g).naturality,
      Category.assoc, baseMap_project, project_equivariant_assoc]

theorem baseMap_cartesian (a : m ⟶ n) :
    IsPullback (P.baseLevel f m).p (P.baseMap f a) (X.map a) (P.baseLevel f n).p := by
  refine IsPullback.mk' (P.baseMap_over f a).symm ?_ ?_
  · intro T s t hp ha
    apply P.baseLevel_ext f hp
    apply (P.cartesian a).hom_ext
    · rw [Category.assoc, project_over, ← Category.assoc, hp, Category.assoc, Category.assoc,
        project_over]
    · rw [Category.assoc, ← baseMap_project, ← Category.assoc, ha, Category.assoc,
        baseMap_project, Category.assoc]
  · intro T x y h
    have he : (x ≫ f.app m) ≫ Y.map a = (y ≫ P.project f n) ≫ P.p.app n := by
      rw [Category.assoc, ← f.naturality, ← Category.assoc, h, Category.assoc, Category.assoc,
        project_over]
    obtain ⟨z, hz, hq⟩ := (P.cartesian a).exists_lift _ _ he
    let w := (P.level m).lift (f.app m) x z hz.symm
    have hp : w ≫ (P.baseLevel f m).p = x := (P.level m).lift_over _ _ _ _
    have hd : w ≫ P.project f m = z := (P.level m).lift_down _ _ _ _
    refine ⟨w, hp, P.baseLevel_ext f ?_ ?_⟩
    · rw [Category.assoc, baseMap_over, ← Category.assoc, hp, h]
    · rw [Category.assoc, baseMap_project, ← Category.assoc, hd, hq]

/-- The principal fibration pulled back along a simplicial map. -/
def baseChange : PrincipalFibration G X where
  Y :=
    { obj n := (P.baseLevel f n).Y
      map a := P.baseMap f a
      map_id := P.baseMap_id f
      map_comp := P.baseMap_comp f }
  p := ⟨fun n => (P.baseLevel f n).p, fun _ _ a => P.baseMap_over f a⟩
  act g := ⟨fun n => (P.baseLevel f n).act g, fun _ _ a => P.baseMap_equivariant f a g⟩
  one := NatTrans.ext (funext fun n => (P.baseLevel f n).one)
  mul g h := NatTrans.ext (funext fun n => (P.baseLevel f n).mul g h)
  over g := NatTrans.ext (funext fun n => (P.baseLevel f n).over g)
  principal := (P.level (op ⦋0⦌)).pulled_principal _ P.principal
  cartesian a := P.baseMap_cartesian f a

/-- The projection is a simplicial morphism. -/
def projection : (P.baseChange f).Y ⟶ P.Y where
  app := P.project f
  naturality _ _ a := P.baseMap_project f a

@[reassoc]
theorem projection_over : P.projection f ≫ P.p = (P.baseChange f).p ≫ f :=
  NatTrans.ext (funext (P.project_over f))

@[reassoc]
theorem projection_equivariant (g : G) :
    (P.baseChange f).act g ≫ P.projection f = P.projection f ≫ P.act g :=
  NatTrans.ext (funext fun n => P.project_equivariant f n g)

theorem projection_cartesian (n : SimplexCategoryᵒᵖ) :
    IsPullback ((P.baseChange f).p.app n) ((P.projection f).app n) (f.app n) (P.p.app n) :=
  IsPullback.of_hasPullback _ _

end PrincipalFibration

end EtaleHomotopy
