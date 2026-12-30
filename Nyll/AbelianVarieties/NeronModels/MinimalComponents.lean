/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sheaves.Stalks
public import Nyll.AbelianVarieties.NeronModels.Basic
public import Nyll.AbelianVarieties.NeronModels.Density
public import Nyll.AbelianVarieties.NeronModels.AbelianExtensions
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Nyll.AbelianVarieties.NeronModels.Differentials.ComponentData
public import Nyll.AbelianVarieties.NeronModels.Differentials.Components
public import Nyll.AbelianVarieties.NeronModels.Differentials.Order
public import Nyll.SchemeTheory.RingTheory.Differentials.TopForms
public import Nyll.AbelianVarieties.NeronModels.LocalExtensionCharts
public import Nyll.AbelianVarieties.NeronModels.ModelCovers
public import Nyll.AbelianVarieties.NeronModels.ModelFamilies
public import Nyll.AbelianVarieties.NeronModels.StalkExtensions
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.SchemeTheory.RingTheory.Differentials.Basic
public import Nyll.SchemeTheory.Modules.Differentials.Sections
public import Nyll.SchemeTheory.LocalGeometry.StalkPullbacks
import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.KaehlerDifferentials
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.RingTheory.Smooth.AlgebraFormallyEtaleFormallySmooth
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Minimal components measured by top differential forms

Construct a finite family of components with least differential order, identify locally
isomorphic members, and compare stalks of compatible multiplication charts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian TopologicalSpace Topology
open scoped TensorProduct

attribute [local instance] AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule

universe u

section

namespace AbelianVarieties.NOSProofs.MinimalComponentSmoothness

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
    GoodReductionJacobian
open scoped TensorProduct

namespace StalkCharts

/-- Transport a localized pushout across changes of the input and output
charts before comparing differentials. Only the two coordinate identities
are needed to identify the structural maps. -/
private theorem cotangentChart (R A B C D E : Type u)
    [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    [Algebra R A] [Algebra R B] [Algebra R D] [Algebra R E] [Algebra A E] [Algebra D E]
    [IsScalarTower R A E] [IsScalarTower R D E]
    (ψ : A ⊗[R] B →+* C) (M : Submonoid (A ⊗[R] B))
    (loc : let : Algebra (A ⊗[R] B) C := ψ.toAlgebra; IsLocalization M C)
    (b : D ≃ₐ[R] B) (e : C ≃+* E)
    (first : ∀ x : A, e (ψ (x ⊗ₜ[R] 1)) = algebraMap A E x)
    (second : ∀ y : D, e (ψ (1 ⊗ₜ[R] b y)) = algebraMap D E y) :
    Function.Bijective ((KaehlerDifferential.map R A E E).restrictScalars E ∘ₗ
      KaehlerDifferential.mapBaseChange R D E) := by
  let k : (A ⊗[R] D) ≃ₐ[R] (A ⊗[R] B) := Algebra.TensorProduct.congr AlgEquiv.refl b
  have coord (x : A) (y : D) : k (x ⊗ₜ[R] y) = x ⊗ₜ[R] b y := by
    dsimp only [k]
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    rfl
  let : Algebra (A ⊗[R] B) C := ψ.toAlgebra
  have : IsLocalization M C := loc
  let N := M.map (k.symm.toRingEquiv : (A ⊗[R] B) ≃* (A ⊗[R] D))
  let : Algebra (A ⊗[R] D) C := (ψ.comp k.toRingEquiv.toRingHom).toAlgebra
  have : IsLocalization N C :=
    IsLocalization.isLocalization_of_base_ringEquiv M C k.symm.toRingEquiv
  let : Algebra (A ⊗[R] D) E := (e.toRingHom.comp (ψ.comp k.toRingEquiv.toRingHom)).toAlgebra
  let d : C ≃ₐ[A ⊗[R] D] E := AlgEquiv.ofCommutes (e := e) (fun _ => rfl)
  have : IsLocalization N E := IsLocalization.isLocalization_of_algEquiv N d
  have : IsScalarTower A (A ⊗[R] D) E := IsScalarTower.of_algebraMap_eq fun x => by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    change _ = e (ψ (k (x ⊗ₜ[R] 1)))
    rw [coord, map_one, first]
  have : IsLocalization (⊥ : Submonoid A) A := IsLocalization.self bot_le
  refine KaehlerDifferential.bijective_map_comp_mapBaseChange_of_isLocalization_tensorProduct
    R A A D E ⊥ ?_ N
  refine RingHom.ext fun y => ?_
  change e (ψ (k (1 ⊗ₜ[R] y))) = _
  rw [coord, second]

theorem bijective_map_comp_mapBaseChange_stalk_of_isOpenImmersion
    {R : Type u} [CommRing R] {X Z U : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : Z ⟶ Spec (CommRingCat.of R))
    (ι : U ⟶ pullback z f) [IsOpenImmersion ι] (u : ↥U)
    (g : U ⟶ Z) (hg : g = ι ≫ pullback.fst z f)
    [algRZ : Algebra R (Z.presheaf.stalk (g u))]
    (halgZ : Z.fromSpecStalk (g u) ≫ z = Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk
      (g u)))))
    [Algebra R (X.presheaf.stalk ((pullback.snd z f).base (ι.base u)))]
    (halgX : X.fromSpecStalk ((pullback.snd z f).base (ι.base u)) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ((pullback.snd z f).base (ι.base
        u))))))
    (O₀ : Type u) [CommRing O₀] [Algebra R O₀] (φ : O₀ →+* (X.presheaf.stalk ((pullback.snd z
      f).base (ι.base u))))
    (hφ : Function.Bijective φ) (hφR : φ.comp (algebraMap R O₀) = algebraMap R (X.presheaf.stalk
      ((pullback.snd z f).base (ι.base u))))
    [Algebra R (U.presheaf.stalk u)]
    [algZU : Algebra (Z.presheaf.stalk (g u)) (U.presheaf.stalk u)]
    [Algebra O₀ (U.presheaf.stalk u)]
    (hA : ∀ a, algebraMap (Z.presheaf.stalk (g u)) (U.presheaf.stalk u) a =
      (g.stalkMap u).hom a)
    (hB : ∀ b, algebraMap O₀ (U.presheaf.stalk u) b = ((ι ≫ pullback.snd z f).stalkMap u).hom (φ b))
    [towerRZU : IsScalarTower R (Z.presheaf.stalk (g u)) (U.presheaf.stalk u)] [IsScalarTower R O₀
      (U.presheaf.stalk u)] :
    Function.Bijective
      ((KaehlerDifferential.map R (Z.presheaf.stalk (g u)) (U.presheaf.stalk u) (U.presheaf.stalk
        u)).restrictScalars (U.presheaf.stalk u) ∘ₗ
        KaehlerDifferential.mapBaseChange R O₀ (U.presheaf.stalk u)) := by
  subst hg
  let : Algebra R (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) := algRZ
  let : Algebra (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u)))
      (U.presheaf.stalk u) := algZU
  have : IsScalarTower R (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u)))
      (U.presheaf.stalk u) := towerRZU
  have hA' (a : Z.presheaf.stalk (pullback.fst z f (ι u))) :
      algebraMap (Z.presheaf.stalk (pullback.fst z f (ι u))) (U.presheaf.stalk u) a =
        (ι.stalkMap u).hom (((pullback.fst z f).stalkMap (ι u)).hom a) := by
    refine (hA a).trans ?_
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  have hB' (b : O₀) : algebraMap O₀ (U.presheaf.stalk u) b =
      (ι.stalkMap u).hom (((pullback.snd z f).stalkMap (ι u)).hom (φ b)) := by
    rw [hB, Scheme.Hom.stalkMap_comp]
    rfl
  obtain ⟨ψ, left, right, loc⟩ := projectedLocalization f z (ι u) halgZ halgX
  let B := X.presheaf.stalk (pullback.snd z f (ι u))
  let C := (pullback z f).presheaf.stalk (ι u)
  let P := Ideal.comap ψ (IsLocalRing.maximalIdeal C)
  have : P.IsPrime := Ideal.comap_isPrime _ ψ
  let src : O₀ ≃ₐ[R] B :=
    AlgEquiv.ofBijective { toRingHom := φ, commutes' := fun r => RingHom.congr_fun hφR r } hφ
  let dst := (asIso (ι.stalkMap u)).commRingCatIsoToRingEquiv
  refine cotangentChart R _ B C O₀ _ ψ P.primeCompl loc src dst ?_ ?_
  · intro x
    exact (congrArg dst (DFunLike.congr_fun left x)).trans (hA' x).symm
  · intro y
    exact (congrArg dst (DFunLike.congr_fun right (φ y))).trans (hB' y).symm

end StalkCharts

/-- Structure on an individual stalk is compatible with every morphism
over the base. Use the two maps from the affine test scheme of the stalk. -/
private theorem compatibleStalk {R : Type u} [CommRing R] {Y Z : Scheme.{u}}
    (i : Y ⟶ Z) (z : Z ⟶ Spec (.of R)) (p : Y)
    (t : Y ⟶ Spec (.of R)) (h : i ≫ z = t) :
    let : Algebra R (Y.presheaf.stalk p) := stalkAlgebra t p
    let : Algebra R (Z.presheaf.stalk (i p)) := stalkAlgebra z (i p)
    let : Algebra (Z.presheaf.stalk (i p)) (Y.presheaf.stalk p) := (i.stalkMap p).hom.toAlgebra
    IsScalarTower R (Z.presheaf.stalk (i p)) (Y.presheaf.stalk p) := by
  intro left right chart
  apply IsScalarTower.of_algebraMap_eq'
  have square : CommRingCat.ofHom (stalkAlgebraMap t p) =
      CommRingCat.ofHom (stalkAlgebraMap z (i p)) ≫ i.stalkMap p := by
    apply Spec.map_injective
    have src : Y.fromSpecStalk p ≫ t = Spec.map (CommRingCat.ofHom (stalkAlgebraMap t p)) :=
      fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra t p
    have dst : Z.fromSpecStalk (i p) ≫ z = Spec.map (CommRingCat.ofHom (stalkAlgebraMap z (i p))) :=
      fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra z (i p)
    rw [Spec.map_comp, ← src, ← dst, ← Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc, h]
  exact congrArg CommRingCat.Hom.hom square

private theorem projectGeneric {R : Type u} [CommRing R] [IsLocalRing R] {Y Z : Scheme.{u}}
    (i : Y ⟶ Z) [Flat i] (z : Z ⟶ Spec (.of R))
    (t : Y ⟶ Spec (.of R)) (h : i ≫ z = t) (p : Y) (hp : t p = IsLocalRing.closedPoint R)
    (max : ∀ y : Y, y ⤳ p → t y = IsLocalRing.closedPoint R → y = p) :
    z (i p) = IsLocalRing.closedPoint R ∧
      ∀ y : Z, y ⤳ i p → z y = IsLocalRing.closedPoint R → y = i p := by
  subst t
  refine ⟨hp, fun y hy special => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Flat.generalizingMap i hy
  exact congrArg i (max a ha special)

/-- Compatibility of two actions survives a further base change. In the
application the last arrow is the inclusion of a stalk in its fraction field. -/
theorem towerAfter (A B C F : Type u) [CommRing A] [CommRing B] [CommRing C] [CommRing F]
    [Algebra A B] [Algebra B C] [Algebra A C] [Algebra A F] [Algebra B F] [Algebra C F]
    [IsScalarTower A B C] [IsScalarTower B C F] [IsScalarTower A C F] :
    IsScalarTower A B F := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  rw [IsScalarTower.algebraMap_apply A C F, IsScalarTower.algebraMap_apply B C F,
    ← IsScalarTower.algebraMap_apply A B C]

end AbelianVarieties.NOSProofs.MinimalComponentSmoothness

namespace NeronModelInfra

open AbelianVarieties.NOSProofs.MinimalComponentSmoothness
open NeronModelInfra.MinimalComponentData
  (exists_ringHom_stalk_chart_comp_eq_pointGenericFibre_of_forall_specializes)

private theorem compareForms (K K' C D L F : Type u)
    [Field K] [Field K'] [CommRing C] [CommRing D] [Field L] [Field F]
    [Algebra K K'] [Algebra K C] [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K' F]
    [Algebra C F] [Algebra D L] [Algebra L F] [Algebra D F] [IsScalarTower K K' F]
    [towerC : IsScalarTower K C F] [towerD : IsScalarTower K D L] [towerD' : IsScalarTower K D F]
    [IsScalarTower K L F] [IsScalarTower D L F] (d : ℕ)
    (v : ⋀[C]^d (Ω[C⁄K])) (w : ⋀[D]^d (Ω[D⁄K])) (η : ⋀[L]^d (Ω[L⁄K]))
    (same : TopFormOrder.topFormMap K K' C F d v = TopFormOrder.topFormMap K K' D F d w)
    (value : TopFormOrder.topFormMap K K D L d w = η) :
    TopFormOrder.topFormMap K K' F F d (TopFormOrder.topFormMap K K C F d v) =
      TopFormOrder.topFormMap K K' L F d η := by
  rw [TopFormOrder.topFormMap_topFormMap K K K' C F F, same,
    ← TopFormOrder.topFormMap_topFormMap K K K' D L F, value]

private theorem chartPoint {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    (H O F : Type u) [CommRing H] [CommRing O] [CommRing F]
    [Algebra R H] [Algebra R O] [Algebra R F] [Algebra K F] [IsScalarTower R K F]
    [Algebra H O] [Algebra O F] [Algebra H F]
    [IsScalarTower H O F] [IsScalarTower R H F] [IsScalarTower R O F]
    {X U : Scheme.{u}} {f : X ⟶ Spec (.of R)} {s : U ⟶ Spec (.of R)}
    (q : SchemeHomOver s f)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R O))) s)
    (y : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R H))) f)
    (comm : Spec.map (CommRingCat.ofHom (algebraMap H O)) ≫ y.val = x.val ≫ q.val) :
    (pointGenericFibre (K := K) (K' := F) x).val ≫ (genericFibreRestrict R K f s q).val =
      (pointGenericFibre (K := K) (K' := F) y).val := by
  apply pullback.hom_ext
  · rw [Category.assoc, genericFibreRestrict_coe_comp_fst, ← Category.assoc,
      pointGenericFibre_coe_comp_fst, pointGenericFibre_coe_comp_fst, Category.assoc,
      ← comm, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  · rw [Category.assoc, genericFibreRestrict_coe_comp_snd, pointGenericFibre_coe_comp_snd,
      pointGenericFibre_coe_comp_snd]

private theorem smoothStalkComposite {U Y Z : Scheme.{u}} (v : U ⟶ Y) (p : Y ⟶ Z)
    [Smooth (v ≫ p)] (x : U) :
    let φ := (v.stalkMap x).hom.comp (p.stalkMap (v x)).hom
    let : Algebra (Z.presheaf.stalk (p (v x))) (U.presheaf.stalk x) := φ.toAlgebra
    Algebra.FormallySmooth (Z.presheaf.stalk (p (v x))) (U.presheaf.stalk x) ∧
      Function.Injective φ := by
  have mem : x ∈ (v ≫ p).smoothLocus := by rw [Scheme.Hom.smoothLocus_eq_top]; trivial
  have smooth := (Scheme.Hom.mem_smoothLocus).mp mem
  have inj := injective_flat_stalk (v ≫ p) x
  rw [Scheme.Hom.stalkMap_comp] at smooth inj
  exact ⟨smooth, inj⟩

section ComponentComparison

variable
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤)) (hωframe : Scheme.Modules.IsFrameOn ω ⊤)
    (hleft : (∀ (L F : Type u) [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra K F]
      [IsScalarTower K L F]
        (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) gK)
        (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K F))) gK)
        (U' U'' : XK.Opens) (hU' : IsAffineOpen U') (hU'' : IsAffineOpen U'')
        [Algebra Γ(XK, U') F] [Algebra Γ(XK, U'') F],
        let : Algebra K Γ(XK, U') := gK.sectionsAlgebra U'
        let : Algebra K Γ(XK, U'') := gK.sectionsAlgebra U''
        ∀ [IsScalarTower K Γ(XK, U') F] [IsScalarTower K Γ(XK, U'') F],
        Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U') F)) ≫ hU'.fromSpec = x.val →
        Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U'') F)) ≫ hU''.fromSpec =
          (LXK.mul (Spec.map (CommRingCat.ofHom (algebraMap K F)))
            ⟨Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.val,
              (Category.assoc _ _ _).trans
                ((congrArg (fun m => Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ m)
                  a.property).trans
                  ((Spec.map_comp (CommRingCat.ofHom (algebraMap K L))
                    (CommRingCat.ofHom (algebraMap L F))).symm.trans
                    (congrArg (fun q : K →+* F => Spec.map (CommRingCat.ofHom q))
                      (IsScalarTower.algebraMap_eq K L F).symm)))⟩ x).val →
        ∀ (ω' : ⋀[Γ(XK, U')]^d (gK.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(XK, U'')]^d (gK.kaehlerPresheaf.obj (op U''))),
          gK.topToSections d U' ω' = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          gK.topToSections d U'' ω'' = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K L Γ(XK, U'') F d ω'' = TopFormOrder.topFormMap K L Γ(XK, U') F
            d ω'))
    (D : MinimalComponentData R K gK d ω) (hD : D.IsOmegaMinimal)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.val]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hVK : ∀ c (y' : ↥(D.C c).Y), (D.C c).f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).val)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).val ≫ e.val =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).val ≫ (D.C c).e.val)
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).val.base)
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f)) (hη : (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R)
    (hmax : ∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint
      R → y = η)
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z)
      T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).val =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).val)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫ pullback.fst z
      f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.val)
    (hgen : T.y ⤳ τ₀.val.base ⟨η, hηU⟩)

local notation "ηU" => Subtype.mk η hηU
local notation "η'" => v ηU
local notation "pr" => pullback.fst z T.f
local notation "src" => U₀.ι ≫ pullback.snd z f
local notation "s" => U₀.ι ≫ pullback.fst z f ≫ z
local notation "t" => pr ≫ z
local notation "ζ₀" => pr η'
local notation "y₁" => pullback.snd z T.f η'
local notation "ξ" => pullback.snd z f (U₀.ι ηU)

include hωframe hleft hD hyV hVK hjopen hjchart hcover hη hmax hτ₀ hv₁ hv₂ hgen in
/-- Minimality forces equality of component orders and smoothness of the translated chart. -/
theorem
    exists_n_eq_and_formallySmooth_stalk_of_isOmegaMinimal_of_genericFibreRestrict_comp_eq_mul :
    (∃ c : D.ι, T.n = (D.C c).n) ∧
      let : Algebra ((pullback z T.f).presheaf.stalk η') ((U₀ : Scheme.{u}).presheaf.stalk ηU) :=
        (v.stalkMap ηU).hom.toAlgebra
      Algebra.FormallySmooth ((pullback z T.f).presheaf.stalk η')
        ((U₀ : Scheme.{u}).presheaf.stalk ηU) := by
  classical
  let A := Z.presheaf.stalk ζ₀
  let P := (pullback z T.f).presheaf.stalk η'
  let O := (U₀ : Scheme.{u}).presheaf.stalk ηU
  let B := T.Y.presheaf.stalk y₁
  let H := X.presheaf.stalk ξ
  have source : src ≫ f = s := by
    rw [Category.assoc, ← pullback.condition]
  have proj : (v ≫ pr) ≫ z = s := by
    rw [hv₁, Category.assoc]
  have hover : v ≫ t = s := (Category.assoc v pr z).symm.trans proj
  have : Smooth (v ≫ pr) := by rw [hv₁]; infer_instance
  have special : s ηU = IsLocalRing.closedPoint R := hη
  have maximal : ∀ p : (U₀ : Scheme.{u}), p ⤳ ηU → s p = IsLocalRing.closedPoint R → p = ηU :=
    fun p hp eq => U₀.ι.isOpenEmbedding.injective (hmax _ (hp.map U₀.ι.continuous) eq)
  obtain ⟨hζ₀sp, hζ₀max⟩ := projectGeneric (v ≫ pr) z s proj ηU special maximal
  obtain ⟨hξsp, hξmax⟩ := projectGeneric src f s source ηU special maximal
  have hy₁sp : T.f y₁ = IsLocalRing.closedPoint R := by
    change (v ≫ pullback.snd z T.f ≫ T.f) ηU = _
    rw [← pullback.condition, hover]
    exact special
  have hgen₁ : T.y ⤳ y₁ := by
    change T.y ⤳ (v ≫ pullback.snd z T.f) ηU
    rw [hv₂]
    exact hgen
  -- Use canonical base algebras throughout, and derive each scalar
  -- triangle from the corresponding commuting square of schemes.
  let : Algebra R A := stalkAlgebra z ζ₀
  let : Algebra R P := stalkAlgebra t η'
  let : Algebra R O := stalkAlgebra s ηU
  let : Algebra R H := stalkAlgebra f ξ
  let : Algebra R B := stalkAlgebra T.f y₁
  let : Algebra A P := ((pr).stalkMap η').hom.toAlgebra
  let : Algebra P O := (v.stalkMap ηU).hom.toAlgebra
  let : Algebra B P := ((pullback.snd z T.f).stalkMap η').hom.toAlgebra
  let : Algebra H O := ((src).stalkMap ηU).hom.toAlgebra
  let : Algebra A O := ((algebraMap P O).comp (algebraMap A P)).toAlgebra
  let : Algebra B O := ((algebraMap P O).comp (algebraMap B P)).toAlgebra
  have : IsScalarTower R A P := compatibleStalk pr z η' t rfl
  have : IsScalarTower R B P :=
    compatibleStalk (pullback.snd z T.f) T.f η' t pullback.condition.symm
  have : IsScalarTower R P O := compatibleStalk v t ηU s hover
  have : IsScalarTower R H O := compatibleStalk src f ηU s source
  have : IsScalarTower A P O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B P O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R A O := towerAfter R A P O
  have : IsScalarTower R B O := towerAfter R B P O
  have halgZ := fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra z ζ₀
  have halgX := fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra f ξ
  have halgO := fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra s ηU
  have halg₁ := fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra T.f y₁
  obtain ⟨smoothAO, intoO⟩ := smoothStalkComposite v pr ηU
  suffices key : (∃ c : D.ι, T.n = (D.C c).n) ∧
      Function.Bijective (KaehlerDifferential.mapBaseChange A P O) by
    have : Algebra.FormallyEtale P O :=
      Algebra.FormallyEtale.of_formallySmooth_of_bijective_mapBaseChange key.2
    exact ⟨key.1, inferInstanceAs (Algebra.FormallySmooth P O)⟩
  obtain ⟨dom, dom', hfrac⟩ :=
    isFractionRing_stalk_of_genericFibreRestrict_comp_eq_mul_of_pullback_lift
      K LXK d ω X f e Z z uK η T U₀ hηU τ₀ hτ₀ v hv₁ hv₂
  obtain ⟨_, dvr, localO, orderO⟩ :=
    isIndexOneExtension_stalk_of_smooth_of_forall_specializes s ηU special maximal halgO
  obtain ⟨domA, dvrA, localA, orderA⟩ :=
    isIndexOneExtension_stalk_of_smooth_of_forall_specializes z ζ₀ hζ₀sp hζ₀max halgZ
  have : IsLocalHom (algebraMap A O) :=
    @RingHom.isLocalHom_comp _ _ _ _ _ _ (v.stalkMap ηU).hom ((pr).stalkMap η').hom
      (v.prop ηU) ((pr).prop η')
  have hO : Ideal.map (algebraMap A O) (IsLocalRing.maximalIdeal A) =
      IsLocalRing.maximalIdeal O := by
    rw [← orderA.map_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq R A O]
    exact orderO.map_maximalIdeal
  obtain ⟨ϖ, irr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp irr
  -- Build K → Frac(A) → Frac(O) in that order. Composing the embeddings
  -- fixes the action of K on F without a second choice of fraction lift.
  let F := FractionRing O
  let K' := FractionRing A
  have intoA : Function.Injective (algebraMap R K') := by
    rw [IsScalarTower.algebraMap_eq R A K']
    exact (IsFractionRing.injective A K').comp
      (Flat.injective_stalk_of_closedPoint z ζ₀ hζ₀sp halgZ)
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr (by
    rw [IsScalarTower.algebraMap_eq A O F]
    exact (IsFractionRing.injective O F).comp intoO)
  let : Algebra K K' := (IsFractionRing.lift (K := K) intoA).toAlgebra
  let : Algebra K' F := FractionRing.liftAlgebra A F
  let : Algebra K F := ((algebraMap K' F).comp (algebraMap K K')).toAlgebra
  have : IsScalarTower A K' F := FractionRing.isScalarTower_liftAlgebra A F
  have : IsScalarTower R K K' :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap (K := K) intoA r).symm
  have : IsScalarTower K K' F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A P F := towerAfter A P O F
  have : IsScalarTower R A F := towerAfter R A O F
  have : IsScalarTower R B F := towerAfter R B O F
  have : IsScalarTower R H F := towerAfter R H O F
  have : IsScalarTower R K' F := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R A K', ← IsScalarTower.algebraMap_apply A K' F,
      ← IsScalarTower.algebraMap_apply R A F]
  have : IsScalarTower R K F := towerAfter R K K' F
  have hbc' :=
    bijective_kaehlerDifferential_map_comp_mapBaseChange_stalk_pullback T.f z η' halgZ halg₁
  have htrans :=
    mul_pointGenericFibre_eq_pointGenericFibre_comp_chart_of_genericFibreRestrict_comp_eq_mul
      K LXK d ω X f e Z z uK η T U₀ hηU τ₀ hτ₀ v hv₁ hv₂ halgZ halgO halg₁ K' F
      (IsScalarTower.algebraMap_eq A O F) (IsScalarTower.algebraMap_eq B O F)
  let target := NeronModelInfra.schemeHomOverComp
    (pointGenericFibre (K := K) (K' := F)
      (⟨T.Y.fromSpecStalk y₁, halg₁⟩ : SchemeHomOver
        (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) T.f)) T.e
  obtain ⟨U'', hU'', mem, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := XK) (U := ⊤) (x := target.val (IsLocalRing.closedPoint F)) trivial
  let : Algebra K Γ(XK, U'') := gK.sectionsAlgebra U''
  obtain ⟨algU'', hKU'', hx''⟩ :=
    AbelianVarieties.NOSProofs.ComponentConstruction.evaluateSections
      gK target.val target.property hU'' mem
  obtain ⟨ωU'', hωU''⟩ := (gK.topToSections_bijective_of_isAffineOpen d hU'').surjective
    ((gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
  obtain ⟨b₁, w₁, hread⟩ :=
    NeronModelInfra.ComponentReading.exists_basis_units_topFormMap_eq_mul_zpow_smul_of_specializes
      ϖ hϖ K hωframe T y₁ hy₁sp hgen₁ halg₁ F U'' hU'' hKU'' hx'' ωU'' hωU''
  obtain ⟨c, φ, _, bij, localφ, linear, fieldAction, tower, base, hxX⟩ :=
    exists_ringHom_stalk_chart_comp_eq_pointGenericFibre_of_forall_specializes
      K d ω D X f e V j hyV hVK hjopen hjchart hcover ξ hξsp hξmax halgX F (by
        rw [IsScalarTower.algebraMap_eq H O F]
        exact (IsFractionRing.injective O F).comp (injective_flat_stalk src ηU))
  -- Identify the representative with the source stalk once. All subsequent
  -- field extensions are along that identification.
  let M := D.C c
  let J := M.Y.presheaf.stalk M.y
  let L := FractionRing J
  let : Algebra R J := M.algebra
  let : Algebra K L := M.algebraK
  let : Algebra J O := ((algebraMap H O).comp φ).toAlgebra
  have : IsScalarTower R K L := M.isScalarTower
  have : IsScalarTower K L F := base
  have : IsScalarTower J L F := by
    have eq : ((algebraMap H F).comp φ).toAlgebra = (inferInstance : Algebra J F) := by
      refine Algebra.algebra_ext _ _ fun r => ?_
      change algebraMap H F (φ r) = algebraMap J F r
      rw [IsScalarTower.algebraMap_apply H O F, IsScalarTower.algebraMap_apply J O F]
      rfl
    exact (congrArg
      (fun a : Algebra J F => @IsScalarTower J L F _ _ a.toSMul) eq).mp tower
  have : IsScalarTower R J O := by
    apply IsScalarTower.of_algebraMap_eq'
    change algebraMap R O = ((algebraMap H O).comp φ).comp (algebraMap R J)
    rw [RingHom.comp_assoc, linear, ← IsScalarTower.algebraMap_eq R H O]
  have : IsScalarTower R J F := towerAfter R J O F
  have : IsLocalHom (algebraMap J O) :=
    @RingHom.isLocalHom_comp _ _ _ _ _ _ ((src).stalkMap ηU).hom φ ((src).prop ηU) localφ
  have : Smooth M.f := M.smooth
  obtain ⟨_, _, localJ, orderJ⟩ :=
    isIndexOneExtension_stalk_of_smooth_of_forall_specializes M.f M.y M.hy M.hmax M.halg
  have hbc := StalkCharts.bijective_map_comp_mapBaseChange_stalk_of_isOpenImmersion
    (algRZ := (inferInstance : Algebra R A)) (algZU := (inferInstance : Algebra A O))
    (towerRZU := (inferInstance : IsScalarTower R A O))
    f z U₀.ι ηU (v ≫ pr) hv₁ halgZ halgX J φ bij linear
    (fun a => (congrArg (fun r : A ⟶ O => r.hom a)
      (Scheme.Hom.stalkMap_comp v pr ηU)).symm) (fun _ => rfl)
  let : Algebra K Γ(XK, M.U) := gK.sectionsAlgebra M.U
  let : Algebra Γ(XK, M.U) L := M.algebraU
  let : Algebra Γ(XK, M.U) F := ((algebraMap L F).comp (algebraMap Γ(XK, M.U) L)).toAlgebra
  have : IsScalarTower Γ(XK, M.U) L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K Γ(XK, M.U) L := M.isScalarTowerU
  have towerU : IsScalarTower K Γ(XK, M.U) F := towerAfter K _ L F
  have : IsFractionRing P F := by
    have eq : ((algebraMap O F).comp (v.stalkMap ηU).hom).toAlgebra =
        (inferInstance : Algebra P F) :=
      Algebra.algebra_ext _ _ fun r => (IsScalarTower.algebraMap_apply P O F r).symm
    exact (congrArg
      (fun a : Algebra P F => @IsLocalization P _ (nonZeroDivisors P) F _ a) eq).mp hfrac
  let a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R O))) s :=
    ⟨(U₀ : Scheme.{u}).fromSpecStalk ηU, halgO⟩
  let b : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R H))) f :=
    ⟨X.fromSpecStalk ξ, halgX⟩
  let q : SchemeHomOver s f := ⟨src, source⟩
  have hxpt : (NeronModelInfra.schemeHomOverComp (pointGenericFibre (K := K) (K' := F) a)
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f s q) e)).val =
      (NeronModelInfra.schemeHomOverComp (pointGenericFibre (K := K) (K' := F) b) e).val := by
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ e.val) (chartPoint K H O F q a b
        (Scheme.SpecMap_stalkMap_fromSpecStalk src (x := ηU))))
  have hleftη : TopFormOrder.topFormMap K K' Γ(XK, U'') F d ωU'' = TopFormOrder.topFormMap K K'
    Γ(XK, (D.C c).U) F d (D.C c).ωU :=
    hleft K' F _ _ (D.C c).U U'' (D.C c).hU hU'' (hxX.trans hxpt.symm) (hx''.trans htrans.symm)
      (D.C c).ωU ωU'' (D.C c).hωU hωU''
  have hX := compareForms (towerC := hKU'')
    (towerD := M.isScalarTowerU) (towerD' := towerU)
    K K' Γ(XK, U'') Γ(XK, M.U) L F d ωU'' M.ωU _ hleftη M.ha
  obtain ⟨order, iso⟩ :=
    TopFormOrder.eq_addOrd_and_bijective_mapBaseChange_of_topFormMap_eq_of_addOrd_le
      R K A K' ϖ hϖ orderA.map_maximalIdeal J L orderJ.map_maximalIdeal
      d M.b M.a M.ha0 B P b₁ w₁ T.n hbc' O F hO hbc
      (TopFormOrder.topFormMap K K Γ(XK, U'') F d ωU'') hread hX (hD.1 c T)
  exact ⟨⟨c, order⟩, iso⟩

end ComponentComparison

end NeronModelInfra
end

section

namespace AbelianVarieties.NOSProofs.MinimalComponentSelection

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
    GoodReductionJacobian TopologicalSpace Topology

noncomputable section

namespace Selection

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
  [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]

/-- Only the relative chart and its generic identification are needed to
compare points in the completion. -/
structure Completion (M : ModelFamily R K gK) (i : M.ι) where
  /-- The completed model. -/
  Y : Scheme.{u}
  /-- The structure morphism of the completion. -/
  str : Y ⟶ Spec (.of R)
  /-- Map of the original chart to the completion. -/
  chart : SchemeHomOver (M.str i) str
  /-- Identification of the generic fibre. -/
  fibre : SchemeHomOver (pullback.snd str (specGenericFibreInclusion R K)) gK
  /-- The generic identification extends that of the original chart. -/
  compatible : schemeHomOverComp (genericFibreRestrict R K str (M.str i) chart) fibre = M.chart i
  /-- The completion is smooth over the base. -/
  smooth : Smooth str
  /-- The completion is separated over the base. -/
  separated : IsSeparated str
  /-- The completion is quasi-compact over the base. -/
  compact : QuasiCompact str
  /-- The generic identification is an isomorphism. -/
  iso : IsIso fibre.val

section Main

variable (M : ModelFamily R K gK) (hfin : Finite M.ι)
  (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
    QuasiCompact (M.str i))

/-- Complete once per index, before taking components. -/
def model (i : M.ι) : Completion K M i := by
  apply Classical.choice
  obtain ⟨smooth, sep, finiteType, compact⟩ := hM i
  obtain ⟨Y, f, j, triangle, e, -, separated, -, qc, iso, -, agrees, extend⟩ :=
    exists_isOpenImmersion_model_isIso_genericFibre_of_isOpenImmersion_chart
      K gK (M.str i) (M.chart i)
  exact ⟨⟨Y, f, ⟨j, triangle⟩, e, agrees, extend inferInstance smooth, separated, qc, iso⟩⟩

scoped instance (i : M.ι) : Smooth (model K M hM i).str := (model K M hM i).smooth
scoped instance (i : M.ι) : IsSeparated (model K M hM i).str := (model K M hM i).separated
scoped instance (i : M.ι) : QuasiCompact (model K M hM i).str := (model K M hM i).compact
scoped instance (i : M.ι) : IsIso (model K M hM i).fibre.val := (model K M hM i).iso

/-- Generic points of the special fibre of one completed model. -/
def centres (i : M.ι) : Set (model K M hM i).Y :=
  {x | (model K M hM i).str x = IsLocalRing.closedPoint R ∧
    ∀ z, z ⤳ x → (model K M hM i).str z = IsLocalRing.closedPoint R → z = x}

/-- A model index together with a generic point of its special fibre. -/
abbrev Idx : Type u := Σ i, ↥(centres K M hM i)

include hfin in
theorem finite_idx : Finite (Idx K M hM) := by
  have : ∀ i, Finite ↥(centres K M hM i) := fun i =>
    (finite_maximal_specialFibre_and_existsUnique_specializes_and_exists_opens
      (model K M hM i).str).1.to_subtype
  infer_instance

variable {d : ℕ} [SmoothOfRelativeDimension d gK] {ω : Γ(gK.topDifferentials d, ⊤)}
  (hω : Scheme.Modules.IsFrameOn ω ⊤)

/-- The differential data in a reading with the model, chart and centre fixed.
Choosing these coordinates together keeps the model and its point definitionally unchanged. -/
structure ReadingCoordinates (ω : Γ(gK.topDifferentials d, ⊤)) {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) (y : Y) where
  /-- The local ring at the chosen point is a domain. -/
  isDomain : IsDomain (Y.presheaf.stalk y)
  /-- This local ring is a discrete valuation ring. -/
  isDiscreteValuationRing : IsDiscreteValuationRing (Y.presheaf.stalk y)
  /-- Base algebra structure of the stalk. -/
  algebra : Algebra R (Y.presheaf.stalk y)
  /-- The algebra structure agrees with the structure morphism. -/
  halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))
  /-- The fraction field as an extension of the generic field. -/
  algebraK : Algebra K (FractionRing (Y.presheaf.stalk y))
  /-- Compatibility of the two base field maps. -/
  isScalarTower : IsScalarTower R K (FractionRing (Y.presheaf.stalk y))
  /-- A local basis of relative differentials. -/
  b : Module.Basis (Fin d) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄R])

  /-- An open chart of the generic scheme. -/
  U : XK.Opens
  /-- The chosen chart is affine. -/
  hU : IsAffineOpen U
  /-- Evaluation of chart functions in the fraction field. -/
  algebraU : Algebra Γ(XK, U) (FractionRing (Y.presheaf.stalk y))
  /-- Evaluation is compatible with the generic field. -/
  isScalarTowerU : let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
    IsScalarTower K Γ(XK, U) (FractionRing (Y.presheaf.stalk y))
  /-- Evaluation induces the specified generic point on the chart. -/
  hx : Spec.map (CommRingCat.ofHom
      (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))) ≫ hU.fromSpec =
    (schemeHomOverComp
      (pointGenericFibre (K := K) (K' := FractionRing (Y.presheaf.stalk y))
        (⟨Y.fromSpecStalk y, halg⟩ :
          SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) f))
      e).val

  /-- An exterior form representing the given section on the chart. -/
  ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U))
  /-- The exterior form agrees with the restricted global form. -/
  hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω
  /-- Coefficient of the form relative to the local basis. -/
  a : FractionRing (Y.presheaf.stalk y)
  /-- Comparison with the top exterior power of the chosen basis. -/
  ha : let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
    TopFormOrder.topFormMap K K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)) d ωU =
      a • TopFormOrder.topFormMap R K (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y)) d
        (exteriorPower.ιMulti (Y.presheaf.stalk y) d b)
  /-- The comparison coefficient is nonzero. -/
  ha0 : a ≠ 0

/-- Assemble the chosen differential data with the fixed model and point. -/
@[reducible] noncomputable def mkReading {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of R)) [hs : Smooth f]
    [hl : LocallyOfFiniteType f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [ho : IsOpenImmersion
      e.val]
    (y : Y) (hy : f.base y = IsLocalRing.closedPoint R)
    (hmax : ∀ y' : Y, y' ⤳ y → f.base y' = IsLocalRing.closedPoint R → y' = y) :
    ComponentReading R K gK d ω :=
  let data : ReadingCoordinates K ω f e y := Classical.choice (by
    obtain ⟨dom, dvr, alg, base, algK, tower, b, U, aff, eval, compat, pt, v, hv, a, ha, nz⟩ :=
      exists_componentReading_data_of_smooth_of_forall_specializes K gK d ω hω f e y hy hmax
    exact ⟨⟨dom, dvr, alg, base, algK, tower, b, U, aff, eval, compat, pt, v, hv, a, ha, nz⟩⟩)
  ⟨Y, f, hs, hl, e, ho, y, hy, hmax,
    data.isDomain, data.isDiscreteValuationRing, data.algebra, data.halg, data.algebraK,
    data.isScalarTower, data.b, data.U, data.hU, data.algebraU, data.isScalarTowerU, data.hx,
    data.ωU, data.hωU, data.a, data.ha, data.ha0⟩

section Members

variable (c : Idx K M hM)

/-- Keep the generic fibre and precisely the special component of the given centre. -/
def neighbourhood : {V : (model K M hM c.1).Y.Opens // c.2.val ∈ V ∧
    (∀ x, (model K M hM c.1).str x ≠ IsLocalRing.closedPoint R → x ∈ V) ∧
    (∀ x, (model K M hM c.1).str x = IsLocalRing.closedPoint R → (x ∈ V ↔ c.2.val ⤳ x))} := by
  apply Classical.choice
  obtain ⟨V, inside, large, forward, backward⟩ :=
    (finite_maximal_specialFibre_and_existsUnique_specializes_and_exists_opens
      (model K M hM c.1).str).2.2 c.2.val c.2.property.1 c.2.property.2
  exact ⟨⟨V, inside, large, fun x hx => ⟨fun h => forward x h hx, backward x hx⟩⟩⟩

/-- Open neighbourhood retaining just the chosen component and the generic fibre. -/
abbrev V := (neighbourhood K M hM c).val
/-- The scheme underlying this neighbourhood. -/
abbrev Yc : Scheme.{u} := ↑(V K M hM c)
/-- The structure morphism on the neighbourhood. -/
abbrev fc := (V K M hM c).ι ≫ (model K M hM c.1).str
/-- The chosen centre as a point of the neighbourhood. -/
abbrev yc : Yc K M hM c := ⟨c.2.val, (neighbourhood K M hM c).property.1⟩

/-- The generic identification restricted to the neighbourhood. -/
def ec : SchemeHomOver (pullback.snd (fc K M hM c) (specGenericFibreInclusion R K)) gK :=
  schemeHomOverComp (genericFibreRestrict R K _ (fc K M hM c) ⟨(V K M hM c).ι, rfl⟩)
    (model K M hM c.1).fibre

scoped instance : IsIso (ec K M hM c).val := by
  let j : SchemeHomOver (fc K M hM c) (model K M hM c.1).str := ⟨(V K M hM c).ι, rfl⟩
  have : IsOpenImmersion j.val := inferInstanceAs (IsOpenImmersion (V K M hM c).ι)
  have : IsIso (genericFibreRestrict R K _ _ j).val :=
    isIso_genericFibreRestrict_of_covers_generic K j
      (fun x h => ⟨⟨x, (neighbourhood K M hM c).property.2.1 x h⟩, rfl⟩)
  change IsIso ((genericFibreRestrict R K _ (fc K M hM c) j).val ≫ (model K M hM c.1).fibre.val)
  infer_instance

scoped instance : QuasiCompact (fc K M hM c) := by
  have : IsLocallyNoetherian (model K M hM c.1).Y :=
    LocallyOfFiniteType.isLocallyNoetherian (model K M hM c.1).str
  have : CompactSpace (model K M hM c.1).Y :=
    QuasiCompact.compactSpace_of_compactSpace (model K M hM c.1).str
  have : IsNoetherian (model K M hM c.1).Y := {}
  have : NoetherianSpace ↥(Yc K M hM c) := NoetherianSpace.set _
  infer_instance

theorem hy_c : fc K M hM c (yc K M hM c) = IsLocalRing.closedPoint R := c.2.property.1

theorem hgen_c (x : Yc K M hM c) (hx : fc K M hM c x = IsLocalRing.closedPoint R) :
    yc K M hM c ⤳ x :=
  (V K M hM c).ι.isOpenEmbedding.isInducing.specializes_iff.mp
    (((neighbourhood K M hM c).property.2.2 x.val hx).mp x.property)

/-- The differential reading at the chosen centre. -/
@[reducible] def Tc : ComponentReading R K gK d ω :=
  mkReading K hω (fc K M hM c) (ec K M hM c) (yc K M hM c) (hy_c K M hM c)
    fun z hz h => Subtype.ext (c.2.property.2 z.val (hz.map (V K M hM c).ι.continuous) h)

end Members

section Reach

variable (hpts : M.CatchesIndexOnePoints)

include hpts in
/-- Locate an arbitrary smooth test point in the same component family.
The test need not carry differential data. -/
theorem locate {Z : Scheme.{u}} (z : Z ⟶ Spec (.of R)) [Smooth z]
    (e : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (x : Z) (hx : z x = IsLocalRing.closedPoint R)
    (maximal : ∀ t, t ⤳ x → z t = IsLocalRing.closedPoint R → t = x) :
    ∃ (c : Idx K M hM) (W : Z.Opens) (hw : x ∈ W) (u : SchemeHomOver (W.ι ≫ z) (fc K M hM c)),
      (genericFibreRestrict R K _ _ u).val ≫ (ec K M hM c).val =
        (genericFibreRestrict R K z (W.ι ≫ z) ⟨W.ι, rfl⟩).val ≫ e.val ∧
      yc K M hM c ⤳ u.val ⟨x, hw⟩ := by
  obtain ⟨i, U, hU, a, ha⟩ := exists_nhds_extension_chart_of_catchesIndexOnePoints
    K M (fun i => (hM i).2.2.1) hpts z e x hx maximal
  let C := model K M hM i
  let b := schemeHomOverComp a C.chart
  let t : (U : Scheme.{u}) := ⟨x, hU⟩
  have special : C.str (b.val t) = IsLocalRing.closedPoint R :=
    (congrArg (fun q : (U : Scheme.{u}) ⟶ Spec (.of R) => q t) b.property).trans hx
  obtain ⟨ξ, ⟨member, gen⟩, -⟩ :=
    (finite_maximal_specialFibre_and_existsUnique_specializes_and_exists_opens C.str).2.1 _ special
  let c : Idx K M hM := ⟨i, ξ, member⟩
  let A := b.val ⁻¹ᵁ V K M hM c
  let W := U.ι ''ᵁ A
  have hw : x ∈ W := ⟨t, ((neighbourhood K M hM c).property.2.2 _ special).mpr gen, rfl⟩
  let r := (U.ι.isoImage A).inv
  have key : (r ≫ A.ι) ≫ U.ι = W.ι :=
    (Category.assoc _ _ _).trans (Scheme.Hom.isoImage_inv_ι _ _)
  let k : SchemeHomOver (W.ι ≫ z) (U.ι ≫ z) := ⟨r ≫ A.ι, by rw [← Category.assoc, key]⟩
  let m := r ≫ (b.val ∣_ V K M hM c)
  have triangle : m ≫ (V K M hM c).ι = k.val ≫ b.val := by
    change (r ≫ (b.val ∣_ V K M hM c)) ≫ _ = (r ≫ A.ι) ≫ _
    rw [Category.assoc, morphismRestrict_ι, Category.assoc]
  let u : SchemeHomOver (W.ι ≫ z) (fc K M hM c) :=
    ⟨m, by unfold fc; rw [← Category.assoc, triangle, Category.assoc, b.property, k.property]⟩
  refine ⟨c, W, hw, u, ?_, hgen_c K M hM c _ ?_⟩
  · let j : SchemeHomOver (fc K M hM c) C.str := ⟨(V K M hM c).ι, rfl⟩
    have factor : schemeHomOverComp u j = schemeHomOverComp k b := Subtype.ext triangle
    have inc : schemeHomOverComp k (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ z) z) =
        (⟨W.ι, rfl⟩ : SchemeHomOver (W.ι ≫ z) z) := Subtype.ext key
    have old : (genericFibreRestrict R K _ _ b).val ≫ C.fibre.val =
        (genericFibreRestrict R K z (U.ι ≫ z) ⟨U.ι, rfl⟩).val ≫ e.val := by
      rw [genericFibreRestrict_coe_eq_pullbackMap z (U.ι ≫ z) ⟨U.ι, rfl⟩ (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)]
      have hC := congrArg Subtype.val C.compatible
      simp only [b, genericFibreRestrict_schemeHomOverComp, NeronModelInfra.schemeHomOverComp_coe,
        Category.assoc] at hC ha ⊢
      rw [hC]
      exact ha
    have compose {P Q L : Scheme.{u}} {p : P ⟶ Spec (.of R)} {q : Q ⟶ Spec (.of R)}
        {l : L ⟶ Spec (.of R)} (α : SchemeHomOver p q) (β : SchemeHomOver q l) :
        (genericFibreRestrict R K _ _ (schemeHomOverComp α β)).val =
          (genericFibreRestrict R K _ _ α).val ≫ (genericFibreRestrict R K _ _ β).val := by
      rw [genericFibreRestrict_schemeHomOverComp]
      rfl
    change (genericFibreRestrict R K _ _ u).val ≫
      (genericFibreRestrict R K _ _ j).val ≫ C.fibre.val = _
    rw [← Category.assoc, ← compose, factor, compose k b, Category.assoc, old,
      ← Category.assoc, ← compose, inc]
  · exact (congrArg (fun q : (W : Scheme.{u}) ⟶ Spec (.of R) => q ⟨x, hw⟩) u.property).trans hx

end Reach

section Rel

section Identification

variable {K}

omit [IsFractionRing R K] [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK]
    [QuasiCompact gK] [SmoothOfRelativeDimension d gK] in
/-- A local comparison can be tested after precomposition with an arbitrary
relative point of its domain. -/
private theorem restrictAgreement (T S : ComponentReading R K gK d ω)
    {W : T.Y.Opens} (e : SchemeHomOver (W.ι ≫ T.f) S.f) (same : T.agreesOn S W e)
    {Z : Scheme.{u}} {z : Z ⟶ Spec (CommRingCat.of R)}
    (a : SchemeHomOver z (W.ι ≫ T.f)) (b : SchemeHomOver z S.f) (c : SchemeHomOver z T.f)
    (ab : a.val ≫ e.val = b.val) (ac : a.val ≫ W.ι = c.val) :
    S.evaluateChart b = T.evaluateChart c := by
  have left : schemeHomOverComp a e = b := Subtype.ext ab
  have right : schemeHomOverComp a (⟨W.ι, rfl⟩ : SchemeHomOver (W.ι ≫ T.f) T.f) = c :=
    Subtype.ext ac
  unfold ComponentReading.agreesOn ComponentReading.evaluateChart at same
  unfold ComponentReading.evaluateChart
  rw [← left, ← right]
  simp only [genericFibreRestrict_schemeHomOverComp, NeronModelInfra.schemeHomOverComp_coe,
    Category.assoc, same]

/-- A common open neighbourhood, presented as an open immersion out of
a neighbourhood in the first model. -/
private def LocalIdentification (T S : ComponentReading R K gK d ω) : Prop :=
  ∃ (W : T.Y.Opens) (hy : T.y ∈ W) (e : SchemeHomOver (W.ι ≫ T.f) S.f),
    IsOpenImmersion e.val ∧ e.val ⟨T.y, hy⟩ = S.y ∧ T.agreesOn S W e

omit [IsFractionRing R K] [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK]
    [QuasiCompact gK] [SmoothOfRelativeDimension d gK] in
private theorem reverseIdentification {T S : ComponentReading R K gK d ω}
    (h : LocalIdentification T S) : LocalIdentification S T := by
  obtain ⟨W, hw, e, he, point, same⟩ := h
  let V := e.val.opensRange
  let i := e.val.isoOpensRange.inv
  have back : i ≫ e.val = V.ι := Scheme.Hom.isoOpensRange_inv_comp _
  have hv : S.y ∈ V := Scheme.Hom.mem_opensRange.mpr ⟨_, point⟩
  let a : SchemeHomOver (V.ι ≫ S.f) (W.ι ≫ T.f) :=
    ⟨i, by rw [← e.property, ← Category.assoc, back]⟩
  let b : SchemeHomOver (V.ι ≫ S.f) T.f := ⟨i ≫ W.ι, (Category.assoc _ _ _).trans a.property⟩
  refine ⟨V, hv, b, inferInstanceAs (IsOpenImmersion (i ≫ W.ι)), ?_,
    (restrictAgreement T S e same a ⟨V.ι, rfl⟩ b back rfl).symm⟩
  have pt : i ⟨S.y, hv⟩ = (⟨T.y, hw⟩ : (W : Scheme.{u})) := by
    apply e.val.isOpenEmbedding.injective
    exact (congrArg (fun f : (V : Scheme.{u}) ⟶ S.Y => f ⟨S.y, hv⟩) back).trans point.symm
  exact congrArg W.ι pt

omit [IsFractionRing R K] [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK]
    [QuasiCompact gK] [SmoothOfRelativeDimension d gK] in
private theorem composeIdentification {T S P : ComponentReading R K gK d ω}
    (h : LocalIdentification T S) (k : LocalIdentification S P) : LocalIdentification T P := by
  obtain ⟨W, hw, e, he, point, same⟩ := h
  obtain ⟨V, hv, d, hd, nextPoint, nextSame⟩ := k
  let A := e.val ⁻¹ᵁ V
  let O := W.ι ''ᵁ A
  have ho : T.y ∈ O := ⟨⟨T.y, hw⟩, show e.val ⟨T.y, hw⟩ ∈ V from point.symm ▸ hv, rfl⟩
  let i := (W.ι.isoImage A).inv
  have inc : (i ≫ A.ι) ≫ W.ι = O.ι :=
    (Category.assoc _ _ _).trans (Scheme.Hom.isoImage_inv_ι _ _)
  let l : SchemeHomOver (O.ι ≫ T.f) (W.ι ≫ T.f) :=
    ⟨i ≫ A.ι, by rw [← Category.assoc, inc]⟩
  let m := i ≫ (e.val ∣_ V)
  have triangle : m ≫ V.ι = l.val ≫ e.val := by
    change (i ≫ (e.val ∣_ V)) ≫ V.ι = (i ≫ A.ι) ≫ e.val
    rw [Category.assoc, morphismRestrict_ι, Category.assoc]
  let r : SchemeHomOver (O.ι ≫ T.f) (V.ι ≫ S.f) :=
    ⟨m, by rw [← Category.assoc, triangle, Category.assoc, e.property, l.property]⟩
  let middle := schemeHomOverComp l e
  let out := schemeHomOverComp r d
  refine ⟨O, ho, out, inferInstanceAs (IsOpenImmersion (m ≫ d.val)), ?_, ?_⟩
  · have hl : l.val ⟨T.y, ho⟩ = (⟨T.y, hw⟩ : (W : Scheme.{u})) := by
      apply W.ι.isOpenEmbedding.injective
      exact congrArg (fun f : (O : Scheme.{u}) ⟶ T.Y => f ⟨T.y, ho⟩) inc
    have hr : m ⟨T.y, ho⟩ = (⟨S.y, hv⟩ : (V : Scheme.{u})) := by
      apply V.ι.isOpenEmbedding.injective
      exact (congrArg (fun f : (O : Scheme.{u}) ⟶ S.Y => f ⟨T.y, ho⟩) triangle).trans
        ((congrArg e.val hl).trans point)
    exact (congrArg d.val hr).trans nextPoint
  · exact (restrictAgreement S P d nextSame r out middle rfl triangle).trans
      (restrictAgreement T S e same l middle ⟨O.ι, rfl⟩ rfl inc)

end Identification

/-- Identification with the fixed completed chart. -/
def Rel' (T : ComponentReading R K gK d ω) (c : Idx K M hM) : Prop :=
  ∃ (W : T.Y.Opens) (hyW : T.y ∈ W) (ε : SchemeHomOver (W.ι ≫ T.f) (fc K M hM c)),
    IsOpenImmersion ε.val ∧ ε.val.base ⟨T.y, hyW⟩ = yc K M hM c ∧
    (genericFibreRestrict R K (fc K M hM c) (W.ι ≫ T.f) ε).val ≫ (ec K M hM c).val =
      T.evaluateChart (z := W.ι ≫ T.f) ⟨W.ι, rfl⟩

/-- Local identification of the neighbourhoods of two centres. -/
def Rel (c c' : Idx K M hM) : Prop := Rel' K M hM (Tc K M hM hω c) c'

theorem rel_refl (c : Idx K M hM) : Rel K M hM hω c c :=
  ⟨⊤, trivial, ⟨(⊤ : (Yc K M hM c).Opens).ι, rfl⟩,
    inferInstanceAs (IsOpenImmersion (⊤ : (Yc K M hM c).Opens).ι), rfl, rfl⟩

theorem rel'_comp (T : ComponentReading R K gK d ω) (c c' : Idx K M hM)
    (h1 : Rel' K M hM T c) (h2 : Rel K M hM hω c c') : Rel' K M hM T c' :=
  composeIdentification (T := T) (S := Tc K M hM hω c) (P := Tc K M hM hω c') h1 h2

theorem rel_symm (c c' : Idx K M hM) (h : Rel K M hM hω c c') : Rel K M hM hω c' c :=
  reverseIdentification (T := Tc K M hM hω c) (S := Tc K M hM hω c') h

theorem rel'_of_n_eq (T : ComponentReading R K gK d ω) (c : Idx K M hM)
    (W : T.Y.Opens) (hyW : T.y ∈ W) (u : SchemeHomOver (W.ι ≫ T.f) (fc K M hM c))
    (hu : (genericFibreRestrict R K (fc K M hM c) (W.ι ≫ T.f) u).val ≫ (ec K M hM c).val =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).val ≫ T.e.val)
    (hgen : yc K M hM c ⤳ u.val.base ⟨T.y, hyW⟩) (heq : T.n = (Tc K M hM hω c).n) :
    Rel' K M hM T c := by
  obtain ⟨-, h2⟩ :=
    NeronModelInfra.ComponentReading.n_le_n_and_isOpenImmersion_of_n_eq_of_specializes K hω T
    (Tc K M hM hω c) W hyW u hu hgen
  obtain ⟨hpt, W', hW', hyW', hoi⟩ := h2 heq
  let a : SchemeHomOver (W'.ι ≫ T.f) (W.ι ≫ T.f) :=
    ⟨T.Y.homOfLE hW', by rw [← Category.assoc, Scheme.homOfLE_ι]⟩
  refine ⟨W', hyW', schemeHomOverComp a u, hoi, ?_, ?_⟩
  · exact (congrArg u.val (Scheme.homOfLE_apply' hW' T.y hyW')).trans hpt
  · exact restrictAgreement T (Tc K M hM hω c) u hu a (schemeHomOverComp a u)
      ⟨W'.ι, rfl⟩ rfl (Scheme.homOfLE_ι _ hW')

end Rel

section Final

variable (LXK : RelativeGroupLaw K gK) (hpts : M.CatchesIndexOnePoints)

include LXK hpts in
theorem nonempty_idx : Nonempty (Idx K M hM) := by
  obtain ⟨c, -⟩ := locate K M hM hpts (𝟙 (Spec (.of R)))
    (LXK.one (pullback.snd (𝟙 _) (specGenericFibreInclusion R K)))
    (IsLocalRing.closedPoint R) rfl (fun _ _ h => h)
  exact ⟨c⟩

end Final

end Main

theorem _root_.NeronModelInfra.exists_minimalComponentData_isOmegaMinimal_of_catchesIndexOnePoints
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (M : ModelFamily R K gK) (hfin : Finite M.ι)
    (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
      QuasiCompact (M.str i))
    (hpts : M.CatchesIndexOnePoints)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤) :
    ∃ D : MinimalComponentData R K gK d ω, D.IsOmegaMinimal := by
  classical
  have : Finite (Idx K M hM) := finite_idx K M hfin hM
  have : Nonempty (Idx K M hM) := nonempty_idx K M hM LXK hpts
  obtain ⟨c₀, hc₀⟩ := Finite.exists_min (fun c : Idx K M hM => (Tc K M hM hω c).n)
  let n₀ := (Tc K M hM hω c₀).n
  let I₁ := {c : Idx K M hM // (Tc K M hM hω c).n = n₀}
  -- The set of charts admitting a local identification determines
  -- the class of a minimal component.
  let neighbours (a : I₁) : Set (Idx K M hM) := {b | Rel K M hM hω a.val b}
  let Q := ↥(Set.range neighbours)
  have : Finite Q := (Set.finite_range neighbours).to_subtype
  let index (a : I₁) : Q := ⟨neighbours a, a, rfl⟩
  have : Nonempty Q := ⟨index ⟨c₀, rfl⟩⟩
  let rep (q : Q) : I₁ := q.property.choose
  have hrep (q : Q) : neighbours (rep q) = q.val := q.property.choose_spec
  have identifies (q q' : Q) (h : Rel K M hM hω (rep q).val (rep q').val) : q = q' := by
    apply Subtype.ext
    rw [← hrep q, ← hrep q']
    ext b
    exact ⟨fun t => rel'_comp K M hM hω (Tc K M hM hω (rep q').val) (rep q).val b
      (rel_symm K M hM hω _ _ h) t,
      fun t => rel'_comp K M hM hω (Tc K M hM hω (rep q).val) (rep q').val b h t⟩
  have compare (T : ComponentReading R K gK d ω) :
      ∃ c : Idx K M hM, (Tc K M hM hω c).n ≤ T.n ∧
        (T.n = (Tc K M hM hω c).n → Rel' K M hM T c) := by
    have : Smooth T.f := T.smooth
    obtain ⟨c, W, hy, u, hu, hg⟩ := locate K M hM hpts T.f T.e T.y T.hy T.hmax
    exact ⟨c, (ComponentReading.n_le_n_and_isOpenImmersion_of_n_eq_of_specializes
      K hω T (Tc K M hM hω c) W hy u hu hg).1,
      rel'_of_n_eq K M hM hω T c W hy u hu hg⟩
  refine ⟨{
    ι := Q
    finite := inferInstance
    nonempty := inferInstance
    C := fun q => Tc K M hM hω (rep q).val
    isSeparated := fun q => inferInstance
    quasiCompact := fun q => inferInstance
    isIso := fun q => inferInstance
    hgen := fun q => hgen_c K M hM (rep q).val
    inequiv := ?_ }, ?_, ?_⟩
  · intro q q' hne U hyU u heq
    apply hne
    let w : (U : Scheme.{u}) := ⟨yc K M hM (rep q).val, hyU⟩
    have hsp : (fc K M hM (rep q').val) (u.val w) = IsLocalRing.closedPoint R :=
      (congrArg (fun g : (U : Scheme.{u}) ⟶ Spec (CommRingCat.of R) => g w) u.property).trans
        (hy_c K M hM (rep q).val)
    have hg : yc K M hM (rep q').val ⤳ u.val.base ⟨yc K M hM (rep q).val, hyU⟩ := hgen_c K M hM (rep
      q').val _ hsp
    have hn : (Tc K M hM hω (rep q).val).n = (Tc K M hM hω (rep q').val).n :=
      (rep q).property.trans (rep q').property.symm
    have r : Rel K M hM hω (rep q).val (rep q').val :=
      rel'_of_n_eq K M hM hω (Tc K M hM hω (rep q).val) (rep q').val U hyU u heq hg hn
    exact identifies q q' r
  · intro q T
    obtain ⟨c, le, -⟩ := compare T
    change (Tc K M hM hω (rep q).val).n ≤ T.n
    rw [(rep q).property]
    exact (hc₀ c).trans le
  · rintro T ⟨q₀, hT⟩
    obtain ⟨c, le, localIso⟩ := compare T
    have minimal : T.n = n₀ := hT.trans (rep q₀).property
    have hc : (Tc K M hM hω c).n = n₀ := le_antisymm (le.trans minimal.le) (hc₀ c)
    let q := index ⟨c, hc⟩
    have related : Rel K M hM hω c (rep q).val := by
      change (rep q).val ∈ q.val
      rw [← hrep q]
      exact rel_refl K M hM hω _
    exact ⟨q, rel'_comp K M hM hω T c (rep q).val (localIso (minimal.trans hc.symm)) related⟩

end Selection

end

end AbelianVarieties.NOSProofs.MinimalComponentSelection
end
