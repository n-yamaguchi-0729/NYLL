/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.StageFrame
public import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Set-valued trivializations and frames

The constant sheaf of sets is the sheaf of functions on connected
components. Isomorphisms with constant sheaves over a slice yield
frames and conversely.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

/-- Set-valued sheaves in the coefficient universe of the simplicial étale site. -/
abbrev SetSheaf (X : SimplicialObject Scheme.{u}) :=
  Sheaf (etaleTopology X) (Type (u + 1))

variable (X : SimplicialObject Scheme.{u}) [LocallyNoetherianLevels X]

/-- Set-valued component functions viewed as a sheaf, functorial in the fiber. -/
def componentTypeSheaf : Type (u + 1) ⥤ SetSheaf X where
  obj S := ⟨componentTypes X S, componentTypes_isSheaf X S⟩
  map f := ⟨{ app _ := ↾fun v c ↦ f (v c)
              naturality _ _ _ := rfl }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A constant function associated to each element of the fiber. -/
def constantTypeToComponent :
    Functor.const (EtaleOpen X)ᵒᵖ ⟶ componentTypeSheaf X ⋙
      sheafToPresheaf (etaleTopology X) (Type (u + 1)) where
  app _ := { app _ := ↾fun v _ ↦ v
             naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

theorem constantTypeToComponent_bijective (S : Type (u + 1)) :
    Presheaf.IsLocallyInjective (etaleTopology X) ((constantTypeToComponent X).app S) ∧
    Presheaf.IsLocallySurjective (etaleTopology X) ((constantTypeToComponent X).app S) := by
  constructor
  · refine ⟨fun {U} a b h x ↦ ?_⟩
    refine ⟨U.unop.obj, 𝟙 _, ?_, x, rfl⟩
    exact congrFun h (ConnectedComponents.mk x)
  · refine ⟨fun {U} s x ↦ ?_⟩
    let T := U.part (ConnectedComponents.mk x)
    let g : T.obj ⟶ U.obj := MorphismProperty.Over.homMk
      (U.partOpen (ConnectedComponents.mk x)).ι rfl
    refine ⟨T.obj, g, ⟨s (ConnectedComponents.mk x), ?_⟩,
      ⟨x, (U.mem_partOpen_iff _).mpr rfl⟩, rfl⟩
    funext c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg s (U.component_partι (ConnectedComponents.mk x) y).symm

/-- The identification of constant sheaves of sets with component functions. -/
def constantTypeSheafComponentsIso :
    constantSheaf (etaleTopology X) (Type (u + 1)) ≅ componentTypeSheaf X := by
  let e := Functor.whiskerRight (constantTypeToComponent X)
    (presheafToSheaf (etaleTopology X) (Type (u + 1)))
  have : IsIso e := by
    apply (NatTrans.isIso_iff_isIso_app e).mpr
    intro S
    exact ((etaleTopology X).W_iff _).mp
      (((etaleTopology X).W_iff_isLocallyBijective _).mpr
        (constantTypeToComponent_bijective X S))
  exact asIso e ≪≫ Functor.isoWhiskerLeft (componentTypeSheaf X)
    (sheafificationNatIso (etaleTopology X) (Type (u + 1))).symm

variable {X} {F : SetSheaf X} {S : Type (u + 1)}

/-- The component description on the site localized at an étale open. -/
def typeOverComponentIso (W : EtaleOpen X) :
    constantSheaf ((etaleTopology X).over W) (Type (u + 1)) ≅
      componentTypeSheaf X ⋙ (etaleTopology X).overPullback (Type (u + 1)) W :=
  Functor.isoWhiskerLeft (Functor.const (EtaleOpen X)ᵒᵖ)
      ((Over.forget W).pushforwardContinuousSheafificationCompatibility
        (Type (u + 1)) ((etaleTopology X).over W) (etaleTopology X)) ≪≫
    Functor.isoWhiskerRight (constantTypeSheafComponentsIso X)
      ((etaleTopology X).overPullback (Type (u + 1)) W)

namespace EtaleFrame

variable {W : EtaleOpen X}

/-- A set-valued sheaf trivialization determines a frame. -/
def ofTypeTrivialization
    (t : ((etaleTopology X).overPullback (Type (u + 1)) W).obj F ≅
      (constantSheaf ((etaleTopology X).over W) (Type (u + 1))).obj S) :
    EtaleFrame F.obj W S := by
  let a := (sheafToPresheaf _ _).mapIso (t ≪≫ (typeOverComponentIso W).app S)
  refine ⟨fun {V} p x ↦ (a.app (op (Over.mk p))).hom ≫
    (↾fun v : ConnectedComponents V.left → S ↦ v x), ?_, ?_⟩
  · intro V p
    refine IsLimit.ofIsoLimit
      (Types.productLimitCone.{u, u + 1} (fun _ : ConnectedComponents V.left ↦ S)).isLimit
      (Cone.ext (a.app (op (Over.mk p))).symm ?_)
    intro i
    exact ((a.app (op (Over.mk p))).inv_hom_id_assoc
      (↾fun v : ConnectedComponents V.left → S ↦ v i.as)).symm
  · intro T V g p x
    let b : Over.mk (g ≫ p) ⟶ Over.mk p := Over.homMk g
    exact a.hom.naturality_assoc b.op (↾fun v : ConnectedComponents T.left → S ↦ v x)

/-- A frame gives the usual trivialization on the localized site. -/
def typeTrivialization (e : EtaleFrame F.obj W S) :
    ((etaleTopology X).overPullback (Type (u + 1)) W).obj F ≅
      (constantSheaf ((etaleTopology X).over W) (Type (u + 1))).obj S := by
  let G := ((etaleTopology X).overPullback (Type (u + 1)) W).obj F
  let H := ((etaleTopology X).overPullback (Type (u + 1)) W).obj ((componentTypeSheaf X).obj S)
  let a (V : (Over W)ᵒᵖ) : G.obj.obj V ≅ H.obj.obj V :=
    (e.isLimit V.unop.hom).conePointUniqueUpToIso
      (Types.productLimitCone.{u, u + 1} (fun _ : ConnectedComponents V.unop.left.left ↦ S)).isLimit
  have ha (V : (Over W)ᵒᵖ) (s : G.obj.obj V) (x : ConnectedComponents V.unop.left.left) :
      (a V).hom s x = e.eval V.unop.hom x s :=
    ConcreteCategory.congr_hom
      ((e.isLimit V.unop.hom).conePointUniqueUpToIso_hom_comp
        (Types.productLimitCone.{u, u + 1} (fun _ ↦ S)).isLimit (Discrete.mk x)) s
  let b : G.obj ≅ H.obj := NatIso.ofComponents a (by
    intro V T g
    apply ConcreteCategory.hom_ext
    intro s
    funext x
    change (a T).hom (G.obj.map g s) x =
      (a V).hom s (schemeComponents.map g.unop.left.left x)
    erw [ha, ha]
    have hn := e.naturality g.unop.left V.unop.hom x
    rw [Over.w g.unop] at hn
    exact ConcreteCategory.congr_hom hn s)
  exact (sheafToPresheaf _ _).preimageIso (X := G) (Y := H) b ≪≫
    ((typeOverComponentIso W).app S).symm

end EtaleFrame

end EtaleHomotopy
