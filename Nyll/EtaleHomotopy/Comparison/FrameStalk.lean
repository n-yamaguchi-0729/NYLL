/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.TypeFrame
public import Nyll.EtaleHomotopy.Comparison.VertexCover
public import Nyll.EtaleHomotopy.Site.Stalks

/-!
# Geometric stalks in a vertex trivialization

A frame over a neighborhood identifies the geometric stalk with the model
fiber. Injectivity is detected by a single lifted point. For surjectivity
we pass to a connected common refinement of two pointed neighborhoods.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]

/-- The geometric stalk of a sheaf of sets on the simplicial étale site. -/
abbrev GeometricPoint.setStalk (a : GeometricPoint X) :
    SetSheaf X ⥤ Type (u + 1) :=
  restrictSheaf X a.level (Type (u + 1)) ⋙ (Scheme.pointSmallEtale a.hom).sheafFiber

namespace EtaleFrame

variable (a : GeometricPoint X)

local notation "Φ" => Scheme.pointSmallEtale a.hom
local notation "ι" => levelInclusion X a.level

private theorem connected_refinement {V : (X.obj a.level).Etale} (v : (Φ).fiber.obj V) :
    ∃ (Z : (X.obj a.level).Etale) (p : Z ⟶ V) (z : (Φ).fiber.obj Z),
      (Φ).fiber.map p z = v ∧ ConnectedSpace Z.left := by
  have : IsLocallyNoetherian V.left := ComponentSections.isLocallyNoetherian ((ι).obj V)
  let x : V.left := v.left (default : Spec (.of a.Ω))
  let T := Scheme.Etale.mk ((componentOpen x).ι ≫ V.hom)
  let p : T ⟶ V := MorphismProperty.Over.homMk (componentOpen x).ι rfl
  let g : Spec (.of a.Ω) ⟶ V.left := v.left
  let t := liftToComponent g x ⟨_, rfl⟩
  have h : t ≫ (componentOpen x).ι = v.left := liftToComponent_ι g x _
  let z : (Φ).fiber.obj T := Over.homMk t (by
    change t ≫ (componentOpen x).ι ≫ V.hom = a.hom
    rw [← Category.assoc, h]
    exact Over.w v)
  exact ⟨T, p, z, Over.OverMorphism.ext h, componentOpen_connectedSpace x⟩

/-- A connected common refinement of any two pointed neighborhoods. -/
theorem connected_common {V W : (X.obj a.level).Etale}
    (v : (Φ).fiber.obj V) (w : (Φ).fiber.obj W) :
    ∃ (Z : (X.obj a.level).Etale) (p : Z ⟶ V) (q : Z ⟶ W) (z : (Φ).fiber.obj Z),
      (Φ).fiber.map p z = v ∧ (Φ).fiber.map q z = w ∧ ConnectedSpace Z.left := by
  obtain ⟨R, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs
    ((Φ).fiber.elementsMk _ v) ((Φ).fiber.elementsMk _ w)
  obtain ⟨Z, k, z, hz, hc⟩ := connected_refinement a R.val
  refine ⟨Z, k ≫ f.hom, k ≫ g.hom, z, ?_, ?_, hc⟩
  · rw [Functor.map_comp, ConcreteCategory.comp_apply, hz]
    exact f.map_val
  · rw [Functor.map_comp, ConcreteCategory.comp_apply, hz]
    exact g.map_val

variable {W : EtaleOpen X} {F : SetSheaf X} {S : Type (u + 1)} (e : EtaleFrame F.obj W S)

omit [LocallyNoetherianLevels X] in
@[reassoc]
theorem const_naturality {V T : EtaleOpen X} (g : T ⟶ V) (p : V ⟶ W) :
    e.const p ≫ F.obj.map g.op = e.const (g ≫ p) := by
  refine e.hom_ext (g ≫ p) fun x ↦ ?_
  erw [Category.assoc, e.naturality, e.const_eval, e.const_eval]

variable {V : (X.obj a.level).Etale}

/-- Send a value in the chosen frame to the corresponding germ. -/
def toStalk (e : EtaleFrame F.obj W S) (v : (Φ).fiber.obj V) (p : (ι).obj V ⟶ W) :
    S ⟶ a.setStalk.obj F :=
  e.const p ≫ (Φ).toPresheafFiber V v ((ι).op ⋙ F.obj)

omit [LocallyNoetherianLevels X] in
theorem toStalk_restrict (v : (Φ).fiber.obj V) (p : (ι).obj V ⟶ W)
    {Z : (X.obj a.level).Etale} (f : Z ⟶ V) (z : (Φ).fiber.obj Z)
    (h : (Φ).fiber.map f z = v) :
    toStalk a e v p = toStalk a e z ((ι).map f ≫ p) := by
  subst v
  unfold toStalk
  rw [← (Φ).toPresheafFiber_w f z]
  exact e.const_naturality_assoc ((ι).map f) p ((Φ).toPresheafFiber Z z ((ι).op ⋙ F.obj))

/-- The model fiber maps bijectively onto the geometric stalk. -/
theorem toStalk_bijective (v : (Φ).fiber.obj V) (p : (ι).obj V ⟶ W) :
    Function.Bijective (toStalk a e v p) := by
  let P := (ι).op ⋙ F.obj
  have : PreservesFilteredColimitsOfSize.{u, u} (forget (Type (u + 1))) :=
    preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1} (forget (Type (u + 1)))
  constructor
  · intro x y h
    obtain ⟨Z, f, z, _, hz⟩ := ((Φ).toPresheafFiber_eq_iff' (P := P) V v
      (e.const p x) (e.const p y)).mp h
    let j := (ι).map f
    let c := ConnectedComponents.mk (z.left (default : Spec (.of a.Ω)))
    have he : e.const p ≫ F.obj.map j.op ≫ e.eval (j ≫ p) c = 𝟙 S := by
      erw [e.naturality, e.const_eval]
    exact (ConcreteCategory.congr_hom he x).symm.trans
      ((congrArg (e.eval (j ≫ p) c) hz).trans (ConcreteCategory.congr_hom he y))
  · intro x
    obtain ⟨B, b, r, hr⟩ := (Φ).toPresheafFiber_jointly_surjective (P := P) x
    obtain ⟨Z, f, g, z, hf, hg, hc⟩ := connected_common a v b
    let q := (ι).map f ≫ p
    have : ConnectedSpace ((ι).obj Z).left := hc
    let i := e.connectedEvalIso q
    refine ⟨i.hom (P.map g.op r), ?_⟩
    rw [toStalk_restrict a e v p f z hf]
    change (Φ).toPresheafFiber Z z P (i.inv (i.hom _)) = _
    have hi : i.inv (i.hom (P.map g.op r)) = P.map g.op r :=
      ConcreteCategory.congr_hom i.hom_inv_id (P.map g.op r)
    erw [hi, (Φ).toPresheafFiber_w_apply, hg, hr]

end EtaleFrame

end EtaleHomotopy
