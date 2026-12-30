/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayBicomplex
public import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated

/-! # Direct image as the matching subpresheaf of a Leray product -/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
  (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R)) (K' : V'.OrderedAffineCover)

namespace cechPushforward

/-- The part of a chart lying over the open set. -/
abbrev chart (U : Z.Opens) (i : K'.ι) : V'.Opens := K'.U i ⊓ p ⁻¹ᵁ U

theorem chart_mono {U U' : Z.Opens} (h : U ≤ U') (i : K'.ι) : chart p K' U i ≤ chart p K' U' i :=
  inf_le_inf_left _ (p.preimage_mono h)

/-- Pullback of functions to the chart. -/
abbrev toChart (U : Z.Opens) (i : K'.ι) : Γ(Z, U) ⟶ Γ(V', chart p K' U i) :=
  p.appLE U _ inf_le_right

private theorem pullScalar (U : Z.Opens) (i : K'.ι) {T : V'.Opens}
    (h : T ≤ chart p K' U i) (a : Γ(Z, U)) :
    (V'.presheaf.map (homOfLE h).op).hom ((toChart p K' U i).hom a) =
      (p.appLE U T (h.trans inf_le_right)).hom a :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (show toChart p K' U i ≫ V'.presheaf.map (homOfLE h).op = p.appLE U T (h.trans inf_le_right)
      by rw [toChart, Scheme.Hom.appLE_map])) a

variable (G : OModulePresheaf (p ≫ πZ))

/-- Compatibility can equivalently be tested on every common subopen. -/
def cocycles (U : Z.Opens) : Submodule R (∀ i, G.obj (chart p K' U i)) where
  carrier := {x | ∀ i j (T : V'.Opens) (h : T ≤ chart p K' U i) (k : T ≤ chart p K' U j),
    G.res h (x i) = G.res k (x j)}
  zero_mem' := fun _ _ _ h k => (map_zero (G.res h)).trans (map_zero (G.res k)).symm
  add_mem' := fun hx hy i j T h k =>
    (map_add (G.res h) _ _).trans ((congrArg₂ (· + ·) (hx i j T h k) (hy i j T h k)).trans
      (map_add (G.res k) _ _).symm)
  smul_mem' := fun a _ hx i j T h k => (LinearMap.map_smul (G.res h) a _).trans
    ((congrArg (a • ·) (hx i j T h k)).trans (LinearMap.map_smul (G.res k) a _).symm)

theorem mem_cocycles_iff (U : Z.Opens) (x : ∀ i, G.obj (chart p K' U i)) :
    x ∈ cocycles p πZ K' G U ↔ ∀ i j,
      G.res (U := chart p K' U i ⊓ chart p K' U j) inf_le_left (x i) =
        G.res (U := chart p K' U i ⊓ chart p K' U j) inf_le_right (x j) := by
  constructor
  · exact fun h i j => h i j _ inf_le_left inf_le_right
  · intro agree i j T h k
    exact (G.res_res (le_inf h k) inf_le_left (x i)).symm.trans
      ((congrArg (G.res (le_inf h k)) (agree i j)).trans (G.res_res (le_inf h k) inf_le_right
        (x j)))

theorem res_mem {U U' : Z.Opens} (h : U ≤ U') (x : cocycles p πZ K' G U') :
    (fun i => G.res (chart_mono p K' h i) (x.val i)) ∈ cocycles p πZ K' G U := by
  intro i j T a b
  rw [G.res_res, G.res_res]
  exact x.property i j T (a.trans (chart_mono p K' h i)) (b.trans (chart_mono p K' h j))

theorem stable (U : Z.Opens) (a : Γ(Z, U))
    (x : (Leray.chartFamilies p πZ G K'.U).obj U) (hx : x ∈ cocycles p πZ K' G U) :
    a • x ∈ cocycles p πZ K' G U := by
  intro i j T h k
  change G.res h ((toChart p K' U i).hom a • x i) =
    G.res k ((toChart p K' U j).hom a • x j)
  rw [G.res_smul, G.res_smul, hx i j T h k, pullScalar, pullScalar]

end cechPushforward

/-- The pushforward computed by compatible families of sections. -/
def cechPushforward (G : OModulePresheaf (p ≫ πZ)) : OModulePresheaf πZ :=
  subpresheaf (Leray.chartFamilies p πZ G K'.U) (cechPushforward.cocycles p πZ K' G)
    (cechPushforward.stable p πZ K' G) fun h x hx =>
      cechPushforward.res_mem p πZ K' G h ⟨x, hx⟩

section Lemmas

variable (G : OModulePresheaf (p ≫ πZ))

@[simp] theorem cechPushforward_obj (U : Z.Opens) :
    (cechPushforward p πZ K' G).obj U = ↥(cechPushforward.cocycles p πZ K' G U) := rfl

namespace cechPushforward

theorem coe_smul (U : Z.Opens) (r : R) (x : (cechPushforward p πZ K' G).obj U) (i : K'.ι) :
    (r • x).val i = r • x.val i := rfl

theorem coe_add (U : Z.Opens) (x y : (cechPushforward p πZ K' G).obj U) (i : K'.ι) :
    (x + y).val i = x.val i + y.val i := rfl

theorem ext {U : Z.Opens} {x y : (cechPushforward p πZ K' G).obj U} (h : ∀ i, x.val i = y.val i) : x
  = y :=
  Subtype.ext (funext h)

/-- Module structure on compatible sections. -/
abbrev sectionsModule (U : Z.Opens) : Module Γ(Z, U) (cocycles p πZ K' G U) :=
  (cechPushforward p πZ K' G).moduleSections U

/-- Scalar multiplication on compatible sections. -/
abbrev sectionsSMul (U : Z.Opens) : SMul Γ(Z, U) (cocycles p πZ K' G U) :=
  (sectionsModule p πZ K' G U).toSMul

/-- Restriction of compatible sections. -/
abbrev resL {U U' : Z.Opens} (h : U ≤ U') :
    cocycles p πZ K' G U' →ₗ[R] cocycles p πZ K' G U :=
  (cechPushforward p πZ K' G).res h

end cechPushforward

end Lemmas

open cechPushforward

variable {G G' : OModulePresheaf (p ≫ πZ)}

/-- Apply maps on each chart that agree on pairwise overlaps. -/
def applyCharts (U : Z.Opens)
    (f : ∀ i, G.obj (chart p K' U i) →ₗ[R] G'.obj (chart p K' U i))
    (square : ∀ i j, ∃ d : G.obj (chart p K' U i ⊓ chart p K' U j) →ₗ[R]
        G'.obj (chart p K' U i ⊓ chart p K' U j),
      d ∘ₗ G.res inf_le_left = G'.res inf_le_left ∘ₗ f i ∧
      d ∘ₗ G.res inf_le_right = G'.res inf_le_right ∘ₗ f j) :
    (cechPushforward p πZ K' G).obj U →ₗ[R] (cechPushforward p πZ K' G').obj U := by
  refine (LinearMap.piMap f).restrict (p := cocycles p πZ K' G U)
    (q := cocycles p πZ K' G' U) ?_
  intro x hx
  apply (mem_cocycles_iff p πZ K' G' U _).mpr
  intro i j
  obtain ⟨d, l, r⟩ := square i j
  exact (LinearMap.congr_fun l (x i)).symm.trans
    ((congrArg d ((mem_cocycles_iff p πZ K' G U x).mp hx i j)).trans
      (LinearMap.congr_fun r (x j)))

/-- Push forward a morphism by applying it chartwise. -/
def Hom.cechPushforward (φ : Hom G G') :
    Hom (cechPushforward p πZ K' G) (cechPushforward p πZ K' G') where
  app U := applyCharts p πZ K' U (G := G) (G' := G') (fun i => φ.app (chart p K' U i))
    fun i j => ⟨φ.app (chart p K' U i ⊓ chart p K' U j), φ.naturality inf_le_left,
      φ.naturality inf_le_right⟩
  app_smul U a x := cechPushforward.ext p πZ K' G' fun i =>
    φ.app_smul (chart p K' U i) ((toChart p K' U i).hom a) (x.val i)
  naturality h := LinearMap.ext fun x => cechPushforward.ext p πZ K' G' fun i =>
    φ.naturality_apply (chart_mono p K' h i) (x.val i)

namespace Hom

@[simp] theorem coe_cechPushforward_app (φ : Hom G G') (U : Z.Opens)
    (x : (OModulePresheaf.cechPushforward p πZ K' G).obj U) (i : K'.ι) :
    ((φ.cechPushforward p πZ K').app U x).val i = φ.app _ (x.val i) := rfl

end Hom

namespace AffHom


/-- View the intersection chart over an affine base open as an affine open subset. -/
abbrev affineChart [IsSeparated πZ] (U : Z.affineOpens) (i : K'.ι) : V'.affineOpens :=
  ⟨OModulePresheaf.cechPushforward.chart p K' U.val i,
    Scheme.OrderedAffineCover.fiberAffineOpen p πZ (K'.isAffineOpen i) U.property⟩

/-- Push forward a morphism defined on affine opens. -/
def cechPushforward [IsSeparated πZ] [IsSeparated p] (φ : AffHom G G') :
    AffHom (OModulePresheaf.cechPushforward p πZ K' G)
      (OModulePresheaf.cechPushforward p πZ K' G') where
  app U := applyCharts p πZ K' U.val (G := G) (G' := G')
    (fun i => φ.app (affineChart p πZ K' U i)) fun i j =>
      let T : V'.affineOpens := ⟨_, AlgebraicGeometry.isAffineOpen_inf_of_isSeparated
        (p ≫ πZ) (affineChart p πZ K' U i).property (affineChart p πZ K' U j).property⟩
      ⟨φ.app T, φ.naturality (U := T) (U' := affineChart p πZ K' U i) inf_le_left,
        φ.naturality (U := T) (U' := affineChart p πZ K' U j) inf_le_right⟩
  app_smul U a x := cechPushforward.ext p πZ K' G' fun i =>
    φ.app_smul (affineChart p πZ K' U i) ((toChart p K' U.val i).hom a) (x.val i)
  naturality {U U'} h := LinearMap.ext fun x => cechPushforward.ext p πZ K' G' fun i =>
    φ.naturality_apply (U := affineChart p πZ K' U i) (U' := affineChart p πZ K' U' i)
      (chart_mono p K' h i) (x.val i)

@[simp] theorem coe_cechPushforward_app [IsSeparated πZ] [IsSeparated p] (φ : AffHom G G') (U :
  Z.affineOpens)
    (x : (OModulePresheaf.cechPushforward p πZ K' G).obj U.val) (i : K'.ι) :
    ((φ.cechPushforward p πZ K').app U x).val i = φ.app (affineChart p πZ K' U i) (x.val i) := rfl

end AffHom

end AlgebraicGeometry.OModulePresheaf
