/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.RingTheory.Differentials.TopForms
public import Nyll.SchemeTheory.Modules.Differentials.Bases
public import Nyll.SchemeTheory.Modules.Differentials.Frames
public import Nyll.SchemeTheory.Modules.Differentials.Sections
public import Nyll.SchemeTheory.Affine.SectionsBaseChange
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackUnitComposition
public import Nyll.SchemeTheory.Modules.KaehlerDifferentials
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Tensor.AffineProjectionFormula

/-! # Functoriality of top forms

The raw exterior powers of Kähler differentials form a presentation on
the affine basis. We use this presentation to construct an action for
every square of ring maps, then apply the two adjunctions for sheafification
and inverse image. The resulting section formula works on arbitrary opens.
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open NeronModelInfra.TopFormOrder
open AbelianVarieties.NOSProofs.AffineExteriorSections
open AbelianVarieties.NOSProofs.TopFormComposition.BenchOTFMComp (topFormMap_ιMulti)
open AbelianVarieties.NOSProofs.AffineGluing
open AlgebraicGeometry.Scheme.PrincipalDescent
open scoped TensorProduct

universe u

namespace SchemeTheory.DifferentialPullback.Construction

section Algebra

variable (R' K' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
  [CommRing O] [Algebra R' O] [CommRing F] [Algebra O F] [Algebra K' F] [Algebra R' F]
  [IsScalarTower R' O F] [IsScalarTower R' K' F] (d : ℕ)

lemma topFormMap_smul (r : O) (x : ⋀[O]^d (Ω[O⁄R'])) :
    NeronModelInfra.TopFormOrder.topFormMap R' K' O F d (r • x) =
      algebraMap O F r • NeronModelInfra.TopFormOrder.topFormMap R' K' O F d x := by
  let _ := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
  exact map_smul (topFormMap R' K' O F d) r x

end Algebra

section Transport

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  {D E : Type u} [CommRing D] [CommRing E] [Algebra A D] [Algebra B E]
  (v : D →+* E) (h : (algebraMap B E).comp (algebraMap A B) = v.comp (algebraMap A D))
  (d : ℕ)

/-- The additive action depends only on the square. Supply the common
algebra structure on the target by the path through the new base. -/
private def act : (⋀[D]^d (Ω[D⁄A])) →+ ⋀[E]^d (Ω[E⁄B]) :=
  let _ := v.toAlgebra
  let _ := ((algebraMap B E).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq' h
  have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' rfl
  let _ := moduleAlong D E (⋀[E]^d (Ω[E⁄B]))
  (topFormMap A B D E d).toAddMonoidHom

private lemma act_smul (r : D) (x : ⋀[D]^d (Ω[D⁄A])) :
    act A B v h d (r • x) = v r • act A B v h d x := by
  let _ := v.toAlgebra
  let _ := ((algebraMap B E).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq' h
  have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' rfl
  exact topFormMap_smul A B D E d r x

private lemma act_eq (x : ⋀[D]^d (Ω[D⁄A])) :
    let _ := v.toAlgebra
    ∀ [Algebra A E] [IsScalarTower A B E] [IsScalarTower A D E],
      act A B v h d x = topFormMap A B D E d x := by
  intro alg algAE left right
  have eq : algAE = ((algebraMap B E).comp (algebraMap A B)).toAlgebra :=
    Algebra.algebra_ext _ _ (IsScalarTower.algebraMap_apply A B E)
  subst algAE
  rfl

end Transport

private theorem compose (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    {D E F : Type u} [CommRing D] [CommRing E] [CommRing F]
    [Algebra A D] [Algebra B E] [Algebra C F]
    (v : D →+* E) (w : E →+* F) (u : D →+* F)
    (hv : (algebraMap B E).comp (algebraMap A B) = v.comp (algebraMap A D))
    (hw : (algebraMap C F).comp (algebraMap B C) = w.comp (algebraMap B E))
    (hu : (algebraMap C F).comp (algebraMap A C) = u.comp (algebraMap A D))
    (e : u = w.comp v) (d : ℕ) (x : ⋀[D]^d (Ω[D⁄A])) :
    act B C w hw d (act A B v hv d x) = act A C u hu d x := by
  let _ := v.toAlgebra
  let _ := w.toAlgebra
  let _ := u.toAlgebra
  have : IsScalarTower D E F := IsScalarTower.of_algebraMap_eq' e
  let _ := ((algebraMap B E).comp (algebraMap A B)).toAlgebra
  let _ := ((algebraMap C F).comp (algebraMap B C)).toAlgebra
  let _ := ((algebraMap C F).comp (algebraMap A C)).toAlgebra
  have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B C F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A C F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq' hv
  have : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq' hw
  have : IsScalarTower A D F := IsScalarTower.of_algebraMap_eq' hu
  exact topFormMap_topFormMap A B C D E F d x

section Geometric

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) (d : ℕ)

lemma tower_sections {V W : X.Opens} (h : W ≤ V) :
    let _ := gX.sectionsAlgebra V
    let _ := gX.sectionsAlgebra W
    let _ := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    IsScalarTower B Γ(X, V) Γ(X, W) := by
  intro _ _ _
  exact IsScalarTower.of_algebraMap_eq fun b => (gX.sectionsRingMap_map_apply (homOfLE h).op b).symm

lemma emap_eq_topFormMap {V W : X.Opens} (h : W ≤ V) (z : ⋀[Γ(X, V)]^d (gX.kaehlerPresheaf.obj (op
    V))) :
    let _ : Algebra B Γ(X, V) := gX.sectionsAlgebra V
    let _ : Algebra B Γ(X, W) := gX.sectionsAlgebra W
    let : Algebra Γ(X, V) Γ(X, W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    ∀ [IsScalarTower B Γ(X, V) Γ(X, W)],
    ExteriorSections.emap gX d h z = NeronModelInfra.TopFormOrder.topFormMap B B Γ(X, V) Γ(X, W) d z
        := by
  intro algV algW algVW tower
  have : IsScalarTower B Γ(X, V) Γ(X, W) := tower
  let _ := moduleAlong Γ(X, V) Γ(X, W) (⋀[Γ(X, W)]^d (Ω[Γ(X, W)⁄B]))
  let m :
      ⋀[Γ(X, V)]^d (Ω[Γ(X, V)⁄B]) →ₗ[Γ(X, V)] ⋀[Γ(X, W)]^d (Ω[Γ(X, W)⁄B]) :=
    PresheafOfModules.ExteriorPower.mapₗ d gX.kaehlerPresheaf (homOfLE h).op
  have eq : m = topFormMap B B Γ(X, V) Γ(X, W) d := by
    refine LinearMap.ext_on_range (exteriorPower.ιMulti_span _ _ _) ?_
    intro m
    exact (ExteriorSections.emap_ιMulti gX d h m).trans
      (topFormMap_ιMulti B B Γ(X, V) Γ(X, W) d m).symm
  exact DFunLike.congr_fun eq z

include hφ in
private theorem square (U : Y.Opens) (W : X.Opens) (le : W ≤ φ ⁻¹ᵁ U) :
    CommRingCat.ofHom (algebraMap A B) ≫ gX.sectionsRingMap W =
      gY.sectionsRingMap U ≫ φ.appLE U W le := by
  rw [Scheme.Hom.sectionsRingMap_comp, hφ]
  unfold Scheme.Hom.sectionsRingMap
  rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, Scheme.Hom.comp_appLE]
  rfl

include hφ in
lemma fac (U : Y.Opens) :
    CommRingCat.ofHom (algebraMap A B) ≫ gX.constToPresheaf.app (op (φ ⁻¹ᵁ U)) =
      gY.constToPresheaf.app (op U) ≫ φ.app U := by
  rw [φ.app_eq_appLE]
  exact square gY gX φ hφ U _ le_rfl

include hφ in
lemma fac_apply (U : Y.Opens) (a : A) :
    φ.app U (gY.constToPresheaf.app (op U) a) =
      gX.constToPresheaf.app (op (φ ⁻¹ᵁ U)) (algebraMap A B a) := by
  exact (ConcreteCategory.congr_hom (fac gY gX φ hφ U) a).symm

private abbrev Forms (U : Y.Opens) := ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))

private theorem res_square {V U : Y.Opens} (le : V ≤ U) :
    let _ := gY.sectionsAlgebra U
    let _ := gY.sectionsAlgebra V
    (algebraMap A Γ(Y, V)).comp (algebraMap A A) =
      (Y.presheaf.map (homOfLE le).op).hom.comp (algebraMap A Γ(Y, U)) := by
  intro _ _
  exact RingHom.ext fun a => (gY.sectionsRingMap_map_apply (homOfLE le).op a).symm

private theorem restrict_eq {V U : Y.Opens} (le : V ≤ U) (x : Forms gY d U) :
    let _ := gY.sectionsAlgebra U
    let _ := gY.sectionsAlgebra V
    ExteriorSections.emap gY d le x =
      act A A (Y.presheaf.map (homOfLE le).op).hom (res_square gY le) d x := by
  intro _ _
  let _ := (Y.presheaf.map (homOfLE le).op).hom.toAlgebra
  have : IsScalarTower A Γ(Y, U) Γ(Y, V) := tower_sections gY le
  exact (emap_eq_topFormMap gY d le x).trans
    (act_eq A A _ (res_square gY le) d x).symm

private def onForms (U : Y.Opens) : Forms gY d U →+ Forms gX d (φ ⁻¹ᵁ U) :=
  let _ := gY.sectionsAlgebra U
  let _ := gX.sectionsAlgebra (φ ⁻¹ᵁ U)
  act A B (φ.app U).hom (congrArg CommRingCat.Hom.hom (fac gY gX φ hφ U)) d

private theorem target_res (U : Y.Opens) (W : X.Opens) (le : W ≤ φ ⁻¹ᵁ U) (x : Forms gY d U) :
    let _ := gY.sectionsAlgebra U
    let _ := gX.sectionsAlgebra W
    ExteriorSections.emap gX d le (onForms gY gX φ hφ d U x) =
      act A B (φ.appLE U W le).hom (congrArg CommRingCat.Hom.hom
        (square gY gX φ hφ U W le)) d x := by
  intro _ _
  let _ := gX.sectionsAlgebra (φ ⁻¹ᵁ U)
  rw [restrict_eq]
  exact compose A B B (φ.app U).hom (X.presheaf.map (homOfLE le).op).hom
    (φ.appLE U W le).hom (congrArg CommRingCat.Hom.hom (fac gY gX φ hφ U)) (res_square gX le)
    (congrArg CommRingCat.Hom.hom (square gY gX φ hφ U W le)) rfl d x

private theorem natural {V U : Y.Opens} (le : V ≤ U) (x : Forms gY d U) :
    onForms gY gX φ hφ d V (ExteriorSections.emap gY d le x) =
      ExteriorSections.emap gX d (φ.preimage_mono le) (onForms gY gX φ hφ d U x) := by
  let _ := gY.sectionsAlgebra U
  let _ := gY.sectionsAlgebra V
  let _ := gX.sectionsAlgebra (φ ⁻¹ᵁ V)
  rw [target_res, restrict_eq]
  exact compose A A B (Y.presheaf.map (homOfLE le).op).hom (φ.app V).hom
    (φ.appLE U (φ ⁻¹ᵁ V) (φ.preimage_mono le)).hom
    (res_square gY le) (congrArg CommRingCat.Hom.hom (fac gY gX φ hφ V))
    (congrArg CommRingCat.Hom.hom (square gY gX φ hφ U (φ ⁻¹ᵁ V) (φ.preimage_mono le)))
    (congrArg CommRingCat.Hom.hom (φ.naturality (homOfLE le).op).symm) d x

private theorem raw_exists : ∃ a : gY.topPresheaf d ⟶ ((Scheme.Modules.pushforward φ).obj
    (gX.topDifferentials d)).val, ∀ (U : Y.Opens) (x : Forms gY d U),
      a.app (op U) x = gX.topToSections d (φ ⁻¹ᵁ U) (onForms gY gX φ hφ d U x) := by
  let f (U : Y.Opens) := (gX.topToSectionsₗ d (φ ⁻¹ᵁ U)).toAddMonoidHom.comp
    (onForms gY gX φ hφ d U)
  refine ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (f U.unop)
      naturality := ?_ } ?_, fun _ _ => rfl⟩
  · intro U V i
    apply ConcreteCategory.hom_ext
    intro x
    let le : V.unop ≤ U.unop := i.unop.le
    exact (congrArg (gX.topToSections d (φ ⁻¹ᵁ V.unop))
      (natural gY gX φ hφ d le x)).trans
      (ExteriorSections.resD_top gX d (φ.preimage_mono le) _).symm
  · intro U r x
    let _ := gY.sectionsAlgebra U.unop
    let _ := gX.sectionsAlgebra (φ ⁻¹ᵁ U.unop)
    let F := gX.topToSectionsₗ d (φ ⁻¹ᵁ U.unop)
    exact (congrArg F (act_smul A B (φ.app U.unop).hom
      (congrArg CommRingCat.Hom.hom (fac gY gX φ hφ U.unop)) d r x)).trans (map_smul F _ _)

private def extend {P : Y.PresheafOfModules} {N : Y.Modules} (a : P ⟶ N.val) :
    (Scheme.Modules.sheafify Y).obj P ⟶ N :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv P N).symm a

private theorem extend_unit {P : Y.PresheafOfModules} {N : Y.Modules} (a : P ⟶ N.val)
    (U : Y.Opens) (x : P.obj (op U)) :
    (extend a).app U ((η P).app (op U) x) = a.app (op U) x := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  have e := (adj.homEquiv_unit P N (extend a)).symm.trans
    ((adj.homEquiv P N).apply_symm_apply a)
  exact congrArg (fun t : P ⟶ N.val => (t.app (op U)).hom x) e

private def present : gY.topPresheaf d ⟶ (gY.topDifferentials d).val :=
  PresheafOfModules.exteriorPowerMap (R := Y.sheaf.obj) d (η gY.kaehlerPresheaf) ≫
    η (ExteriorSections.pre gY d)

private theorem presentation_iso : IsIso (extend (present gY d)) := by
  apply Scheme.Modules.isIso_of_bijective_affine_sections
  intro U aff
  have h := comparison (gY.topPresheaf d)
    (localizes_exterior gY.kaehlerPresheaf gY.kaehler_localizes d) aff
  let t := extend (present gY d)
  have ht : Function.Bijective (fun x : (gY.topPresheaf d).obj (op U) =>
      t.app U ((η (gY.topPresheaf d)).app (op U) x)) := by
    simp only [t, extend_unit]
    exact gY.topToSections_bijective_of_isAffineOpen d aff
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := h.surjective x
    obtain ⟨y, rfl⟩ := h.surjective y
    exact congrArg ((η (gY.topPresheaf d)).app (op U)).hom (ht.injective hxy)
  · intro y
    obtain ⟨x, hx⟩ := ht.surjective y
    exact ⟨(η (gY.topPresheaf d)).app (op U) x, hx⟩

private def canonical :
    (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d :=
  have := presentation_iso gY d
  ((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv _ _).symm
    (inv (extend (present gY d)) ≫ extend ((raw_exists gY gX φ hφ d).choose))

private lemma canonical_app (U : Y.Opens) (x : Forms gY d U) :
    (canonical gY gX φ hφ d).app (φ ⁻¹ᵁ U)
      (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U x)) =
    gX.topToSections d (φ ⁻¹ᵁ U) (onForms gY gX φ hφ d U x) := by
  have := presentation_iso gY d
  let y := (η (gY.topPresheaf d)).app (op U)
    (show (gY.topPresheaf d).obj (op U) from x)
  have py : (extend (present gY d)).app U y = gY.topToSections d U x :=
    extend_unit (present gY d) U _
  unfold canonical
  rw [Scheme.Modules.homEquiv_symm_app_pullbackLocalSection, ← py]
  have e := congrArg (fun a => Scheme.Modules.Hom.app a U y)
    (IsIso.hom_inv_id_assoc (extend (present gY d)) (extend ((raw_exists gY gX φ hφ d).choose)))
  exact e.trans ((extend_unit (raw_exists gY gX φ hφ d).choose U _).trans
    ((raw_exists gY gX φ hφ d).choose_spec U x))

include hφ in
private lemma canonical_spec :
      ∀ (U : Y.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ φ ⁻¹ᵁ U),
        let _ : Algebra A Γ(Y, U) := gY.sectionsAlgebra U
        let _ : Algebra B Γ(X, W) := gX.sectionsAlgebra W
        let _ : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              ((canonical gY gX φ hφ d).app (φ ⁻¹ᵁ U)
                (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W
              (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η) := by
  intro U _ W _ le a b c lr left right x
  rw [canonical_app]
  refine (ExteriorSections.resD_top gX d le _).trans ?_
  apply congrArg (gX.topToSections d W)
  exact (target_res gY gX φ hφ d U W le x).trans
    (act_eq A B _ (congrArg CommRingCat.Hom.hom (square gY gX φ hφ U W le)) d x)

end Geometric

end SchemeTheory.DifferentialPullback.Construction

open SchemeTheory.DifferentialPullback.Construction

namespace AlgebraicGeometry.Scheme.Hom

theorem exists_hom_pullback_topDifferentials_map_pullbackLocalSection_topToSections_eq
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) (d : ℕ) :
    ∃ θ : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d,
      ∀ (U : Y.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ φ ⁻¹ᵁ U),
        let _ := gY.sectionsAlgebra U
        let _ := gX.sectionsAlgebra W
        let : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W
              (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η) := by
  exact ⟨_, canonical_spec gY gX φ hφ d⟩

end AlgebraicGeometry.Scheme.Hom

namespace SchemeTheory.DifferentialPullback.Locality

theorem app_naturality {X : Scheme.{u}} {M N : X.Modules} (θ : M ⟶ N) {V W : X.Opens} (i : W ⟶ V)
    (x : Γ(M, V)) :
    N.presheaf.map i.op (θ.app V x) = θ.app W (M.presheaf.map i.op x) := by
  exact (PresheafOfModules.naturality_apply θ.val i.op x).symm

theorem algebraMap_comm {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (U : Y.Opens) (W : X.Opens) (hWU : W ≤ φ ⁻¹ᵁ U) (a : A) :
    (φ.appLE U W hWU) ((gY.constToPresheaf.app (op U)) a) =
      (gX.constToPresheaf.app (op W)) (algebraMap A B a) := by
  exact (ConcreteCategory.congr_hom (square gY gX φ hφ U W hWU) a).symm

end SchemeTheory.DifferentialPullback.Locality

namespace AlgebraicGeometry.Scheme.Hom

private theorem ext_forms {A : Type u} [CommRing A] {X Y : Scheme.{u}}
    (gY : Y ⟶ Spec (CommRingCat.of A)) (φ : X ⟶ Y) (d : ℕ) {N : X.Modules}
    (α β : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ N)
    (h : ∀ U : Y.Opens, IsAffineOpen U → ∀ x : Forms gY d U,
      α.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U x)) =
      β.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U x))) : α =
        β := by
  let e := (Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv (gY.topDifferentials d) N
  apply e.injective
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  refine Stacks.Modules.sections_eq_of_basis ((Scheme.Modules.pushforward φ).obj N)
    (W := fun A : Y.affineOpens => A.val) (T := U)
    (fun V _ => AffineSections.refineAffine V) le_rfl _ _ ?_
  intro V le
  let r := (homOfLE le).op
  refine (PresheafOfModules.naturality_apply (e α).val r s).symm.trans
    (Eq.trans ?_ (PresheafOfModules.naturality_apply (e β).val r s))
  obtain ⟨x, hx⟩ := (gY.topToSections_bijective_of_isAffineOpen d V.property).surjective
    ((gY.topDifferentials d).val.map r s)
  rw [← hx]
  exact (Scheme.Modules.app_pullbackLocalSection φ α (gY.topToSections d V.val x)).symm.trans
    ((h V.val V.property x).trans (Scheme.Modules.app_pullbackLocalSection φ β
      (gY.topToSections d V.val x)))

theorem eq_of_map_pullbackLocalSection_topToSections_eq
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) (d : ℕ)
    (θ θ' : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d)
    (hθ : ∀ (U : Y.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ φ ⁻¹ᵁ
        U),
        let _ := gY.sectionsAlgebra U
        let _ := gX.sectionsAlgebra W
        let : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η))
    (hθ' : ∀ (U : Y.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ φ
        ⁻¹ᵁ U),
        let _ := gY.sectionsAlgebra U
        let _ := gX.sectionsAlgebra W
        let : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ'.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η))
                :
    θ = θ' := by
  apply ext_forms gY φ d θ θ'
  intro U hu x
  refine Stacks.Modules.sections_eq_of_basis (gX.topDifferentials d)
    (W := fun A : X.affineOpens => A.val) (T := φ ⁻¹ᵁ U)
    (fun V _ => AffineSections.refineAffine V) le_rfl _ _ ?_
  rintro ⟨W, hw⟩ le
  let _ := gY.sectionsAlgebra U
  let _ := gX.sectionsAlgebra W
  let _ := (φ.appLE U W le).hom.toAlgebra
  let _ := ((algebraMap B Γ(X, W)).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B Γ(X, W) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A Γ(Y, U) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (square gY gX φ hφ U W le))
  exact (hθ U hu W hw le x).trans (hθ' U hu W hw le x).symm

private lemma frame {A : Type u} [CommRing A] {X : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of A)) (d : ℕ) {U : X.Opens} (hu : IsAffineOpen U) :
    let _ := g.sectionsAlgebra U
    ∀ b : Module.Basis (Fin d) Γ(X, U) (Ω[Γ(X, U)⁄A]),
      Scheme.Modules.IsFrameOn (g.topToSections d U (exteriorPower.ιMulti Γ(X, U) d b)) U := by
  intro alg b
  apply g.isFrameOn_topToSections_iotaMulti_of_forall_exists_basis d hu
  intro V le hv _ _ _
  exact g.exists_basis_kaehlerDifferential_map_of_isAffineOpen_le hu hv le b

private lemma transport_basis {R S D E : Type u} [CommRing R] [CommRing S] [CommRing D] [CommRing E]
    [Algebra R S] [Algebra R D] [Algebra D E] [Algebra S E] [Algebra R E]
    [IsScalarTower R D E] [IsScalarTower R S E] [Algebra.IsPushout R S D E]
    {d : ℕ} (b : Module.Basis (Fin d) D (Ω[D⁄R])) :
    ∃ c : Module.Basis (Fin d) E (Ω[E⁄S]),
      topFormMap R S D E d (exteriorPower.ιMulti D d b) = exteriorPower.ιMulti E d c := by
  let e := KaehlerDifferential.tensorKaehlerEquiv R S D E
  let j := TensorProduct.mk D E (Ω[D⁄R]) 1
  let a := e.toLinearMap.restrictScalars D ∘ₗ j
  have eq : a = KaehlerDifferential.map R S D E := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation R D)
    intro r
    change e (1 ⊗ₜ KaehlerDifferential.D R D r) = _
    rw [KaehlerDifferential.map_D]
    exact (KaehlerDifferential.tensorKaehlerEquiv_tmul_D R S D E 1 r).trans (one_smul _ _)
  refine ⟨(Algebra.TensorProduct.basis E b).map e, ?_⟩
  rw [topFormMap_ιMulti]
  apply congrArg (exteriorPower.ιMulti E d)
  funext i
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  exact (DFunLike.congr_fun eq (b i)).symm

theorem
    isIso_of_map_pullbackLocalSection_topToSections_eq_of_isPullback_of_smoothOfRelativeDimension
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : IsPullback φ gX gY (Spec.map (CommRingCat.ofHom (algebraMap A B)))) (d : ℕ)
    [SmoothOfRelativeDimension d gY]
    (θ : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d)
    (hθ : ∀ (U : Y.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ φ ⁻¹ᵁ
        U),
        let _ := gY.sectionsAlgebra U
        let _ := gX.sectionsAlgebra W
        let : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A B Γ(X, W)] [IsScalarTower A Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Y, U) Γ(X, W) d η))
                :
    IsIso θ := by
  classical
  choose U mem hu bases using SchemeTheory.NOSProofs.DifferentialBases.smoothFormChart gY d
  have cover : (⨆ y, U y) = ⊤ := top_unique fun y _ => Opens.mem_iSup.mpr ⟨y, mem y⟩
  let s (y : Y) := gY.topToSections d (U y)
    (exteriorPower.ιMulti Γ(Y, U y) d ((bases y).some : Fin d → gY.kaehlerPresheaf.obj (op (U y))))
  let p (y : Y) := Scheme.Modules.pullbackLocalSection φ (s y)
  refine Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top θ (fun y => φ ⁻¹ᵁ U y)
    (φ.iSup_preimage_eq_top cover) p (fun y => θ.app _ (p y)) ?_ ?_ (fun _ => rfl)
  · intro y
    exact Scheme.Modules.IsFrameOn.pullbackLocalSection φ (frame gY d (hu y) (bases y).some)
  · intro y
    let V := φ ⁻¹ᵁ U y
    let _ := gY.sectionsAlgebra (U y)
    let _ := gX.sectionsAlgebra V
    let _ := (φ.appLE (U y) V le_rfl).hom.toAlgebra
    let _ := ((algebraMap B Γ(X, V)).comp (algebraMap A B)).toAlgebra
    have : IsScalarTower A B Γ(X, V) := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower A Γ(Y, U y) Γ(X, V) :=
      IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom
        (square gY gX φ hφ.w (U y) V le_rfl))
    obtain ⟨hv, push⟩ := gY.isAffineOpen_preimage_and_isPushout_of_isPullback gX φ hφ (U y) (hu y)
    have : Algebra.IsPushout A B Γ(Y, U y) Γ(X, V) := push
    obtain ⟨c, hc⟩ := transport_basis (S := B) (E := Γ(X, V)) (bases y).some
    have h := hθ (U y) (hu y) V hv le_rfl
      (exteriorPower.ιMulti Γ(Y, U y) d (bases y).some)
    erw [show (homOfLE (le_refl V)).op = 𝟙 (op V) from rfl, CategoryTheory.Functor.map_id, hc] at h
    have eq : θ.app V (p y) = gX.topToSections d V (exteriorPower.ιMulti Γ(X, V) d c) := h
    rw [eq]
    exact frame gX d hv c

private theorem pullback_comp_section {X Y Z : Scheme.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    {L : Z.Modules} {M : Y.Modules} {N : X.Modules}
    (f : (Scheme.Modules.pullback ψ).obj L ⟶ M)
    (g : (Scheme.Modules.pullback φ).obj M ⟶ N) (U : Z.Opens) (s : Γ(L, U)) :
    (((Scheme.Modules.pullbackComp φ ψ).app L).inv ≫
      (Scheme.Modules.pullback φ).map f ≫ g).app ((φ ≫ ψ) ⁻¹ᵁ U)
        (Scheme.Modules.pullbackLocalSection (φ ≫ ψ) s) =
      g.app (φ ⁻¹ᵁ ψ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ
        (f.app (ψ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection ψ s))) := by
  have coherence := ConcreteCategory.congr_hom
    (Scheme.Modules.unit_app_comp_pullbackComp_inv φ ψ L U)
    s
  have comp :
      (((Scheme.Modules.pullbackComp φ ψ).app L).inv).app ((φ ≫ ψ) ⁻¹ᵁ U)
        (Scheme.Modules.pullbackLocalSection (φ ≫ ψ) s) =
      Scheme.Modules.pullbackLocalSection φ
        (Scheme.Modules.pullbackLocalSection ψ s) := coherence
  rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, comp,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pullbackLocalSection_app φ f]
  rfl

private theorem canonical_comp
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C] [Algebra A
        C]
    [IsScalarTower A B C]
    {X Y Z : Scheme.{u}} (gZ : Z ⟶ Spec (CommRingCat.of A)) (gY : Y ⟶ Spec (CommRingCat.of B))
    (gX : X ⟶ Spec (CommRingCat.of C))
    (ψ : Y ⟶ Z) (hψ : ψ ≫ gZ = gY ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap B C))) (d : ℕ)
    (sq : (φ ≫ ψ) ≫ gZ = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) :
    canonical gZ gX (φ ≫ ψ) sq d =
      ((Scheme.Modules.pullbackComp φ ψ).app (gZ.topDifferentials d)).inv ≫
        (Scheme.Modules.pullback φ).map (canonical gZ gY ψ hψ d) ≫ canonical gY gX φ hφ d := by
  apply ext_forms gZ (φ ≫ ψ) d
  intro U _ x
  rw [pullback_comp_section φ ψ _ _ U (gZ.topToSections d U x),
    canonical_app gZ gX (φ ≫ ψ) sq d U x, canonical_app gZ gY ψ hψ d U x,
    canonical_app gY gX φ hφ d (ψ ⁻¹ᵁ U)]
  let _ := gZ.sectionsAlgebra U
  let _ := gY.sectionsAlgebra (ψ ⁻¹ᵁ U)
  let _ := gX.sectionsAlgebra (φ ⁻¹ᵁ ψ ⁻¹ᵁ U)
  apply congrArg (gX.topToSections d ((φ ≫ ψ) ⁻¹ᵁ U))
  symm
  exact SchemeTheory.DifferentialPullback.Construction.compose A B C (ψ.app U).hom
    (φ.app (ψ ⁻¹ᵁ U)).hom ((φ ≫ ψ).app U).hom
    (congrArg CommRingCat.Hom.hom (fac gZ gY ψ hψ U))
    (congrArg CommRingCat.Hom.hom (fac gY gX φ hφ (ψ ⁻¹ᵁ U)))
    (congrArg CommRingCat.Hom.hom (fac gZ gX (φ ≫ ψ) sq U))
    (congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_app φ ψ U)) d x

theorem eq_pullbackComp_inv_app_comp_map_comp_of_map_pullbackLocalSection_topToSections_eq
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C] [Algebra A
        C]
    [IsScalarTower A B C]
    {X Y Z : Scheme.{u}} (gZ : Z ⟶ Spec (CommRingCat.of A)) (gY : Y ⟶ Spec (CommRingCat.of B))
    (gX : X ⟶ Spec (CommRingCat.of C))
    (ψ : Y ⟶ Z) (hψ : ψ ≫ gZ = gY ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (φ : X ⟶ Y) (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap B C))) (d : ℕ)
    (θψ : (Scheme.Modules.pullback ψ).obj (gZ.topDifferentials d) ⟶ gY.topDifferentials d)
    (hθψ : ∀ (U : Z.Opens) (_hU : IsAffineOpen U) (W : Y.Opens) (_hW : IsAffineOpen W) (hWU : W ≤ ψ
        ⁻¹ᵁ U),
        let _ := gZ.sectionsAlgebra U
        let _ := gY.sectionsAlgebra W
        let : Algebra Γ(Z, U) Γ(Y, W) := (ψ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(Y, W)] [IsScalarTower A B Γ(Y, W)] [IsScalarTower A Γ(Z, U) Γ(Y, W)]
          (η : ⋀[Γ(Z, U)]^d (gZ.kaehlerPresheaf.obj (op U))),
          (gY.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θψ.app (ψ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection ψ (gZ.topToSections d U η))) =
            gY.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A B Γ(Z, U) Γ(Y, W) d η))
    (θφ : (Scheme.Modules.pullback φ).obj (gY.topDifferentials d) ⟶ gX.topDifferentials d)
    (hθφ : ∀ (U : Y.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ φ
        ⁻¹ᵁ U),
        let _ := gY.sectionsAlgebra U
        let _ := gX.sectionsAlgebra W
        let : Algebra Γ(Y, U) Γ(X, W) := (φ.appLE U W hWU).hom.toAlgebra
        ∀ [Algebra B Γ(X, W)] [IsScalarTower B C Γ(X, W)] [IsScalarTower B Γ(Y, U) Γ(X, W)]
          (η : ⋀[Γ(Y, U)]^d (gY.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θφ.app (φ ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection φ (gY.topToSections d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap B C Γ(Y, U) Γ(X, W) d η))
    (θ : (Scheme.Modules.pullback (φ ≫ ψ)).obj (gZ.topDifferentials d) ⟶ gX.topDifferentials d)
    (hθ : ∀ (U : Z.Opens) (_ : IsAffineOpen U) (W : X.Opens) (_ : IsAffineOpen W) (hWU : W ≤ (φ ≫
        ψ) ⁻¹ᵁ U),
        let _ := gZ.sectionsAlgebra U
        let _ := gX.sectionsAlgebra W
        let : Algebra Γ(Z, U) Γ(X, W) := ((φ ≫ ψ).appLE U W hWU).hom.toAlgebra
        ∀ [Algebra A Γ(X, W)] [IsScalarTower A C Γ(X, W)] [IsScalarTower A Γ(Z, U) Γ(X, W)]
          (η : ⋀[Γ(Z, U)]^d (gZ.kaehlerPresheaf.obj (op U))),
          (gX.topDifferentials d).presheaf.map (homOfLE hWU).op
              (θ.app ((φ ≫ ψ) ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection (φ ≫ ψ) (gZ.topToSections
                  d U η))) =
            gX.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A C Γ(Z, U) Γ(X, W) d η))
                :
    θ = ((Scheme.Modules.pullbackComp φ ψ).app (gZ.topDifferentials d)).inv ≫
      (Scheme.Modules.pullback φ).map θψ ≫ θφ := by
  have sq : (φ ≫ ψ) ≫ gZ = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
    have e : CommRingCat.ofHom (algebraMap A C) =
        CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom (algebraMap B C) := by
      rw [← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq A B C]
    rw [e, Spec.map_comp, Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc]
  rw [gZ.eq_of_map_pullbackLocalSection_topToSections_eq gX (φ ≫ ψ) sq d θ _ hθ
        (canonical_spec gZ gX (φ ≫ ψ) sq d),
      gZ.eq_of_map_pullbackLocalSection_topToSections_eq gY ψ hψ d θψ _ hθψ
        (canonical_spec gZ gY ψ hψ d),
      gY.eq_of_map_pullbackLocalSection_topToSections_eq gX φ hφ d θφ _ hθφ
        (canonical_spec gY gX φ hφ d)]
  exact canonical_comp gZ gY gX ψ hψ φ hφ d sq

end AlgebraicGeometry.Scheme.Hom
