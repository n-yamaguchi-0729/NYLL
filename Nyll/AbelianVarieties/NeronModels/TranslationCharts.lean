/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Nyll.AbelianVarieties.Geometry.RelativeDimension
public import Nyll.AbelianVarieties.Geometry.TopForms
public import Nyll.AbelianVarieties.NeronModels.Differentials.ComponentData
public import Nyll.AbelianVarieties.NeronModels.Differentials.Components
public import Nyll.SchemeTheory.RingTheory.Differentials.TopForms
public import Nyll.AbelianVarieties.NeronModels.LocalExtensionCharts
public import Nyll.AbelianVarieties.NeronModels.MinimalComponents
public import Nyll.AbelianVarieties.NeronModels.ModelCovers
public import Nyll.AbelianVarieties.NeronModels.StalkExtensions
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.SchemeTheory.Morphisms.OpenImmersionCriteria
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.KaehlerDifferentials
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Translation charts from minimal components

Construct local translation charts from minimal differential orders, then glue them into
smooth models with compatible left and right translation charts.
-/

@[expose] public section

attribute [local instance] AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open GoodReductionJacobian (RelativeGroupLaw)
universe u

section Transport

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K]
  {Z X Y B A : Scheme.{u}} {z : Z ⟶ Spec (.of R)} {f : X ⟶ Spec (.of R)}
  {s : Y ⟶ Spec (.of R)} {b : B ⟶ Spec (.of R)} {g : A ⟶ Spec (.of K)}

private noncomputable abbrev graphOver (z : Z ⟶ Spec (.of R))
    (p : X ⟶ Z) (t : SchemeHomOver (p ≫ z) s) : X ⟶ pullback z s :=
  pairOverBase (f := z) (t := p ≫ z) ⟨p, rfl⟩ t

/-- Replacing a factor by an open subscheme preserves and reflects
openness of the graph. -/
private theorem graphChange (z : Z ⟶ Spec (.of R)) (p : X ⟶ Z)
    (t : SchemeHomOver (p ≫ z) s) (j : SchemeHomOver s b) [IsOpenImmersion j.val] :
    IsOpenImmersion (graphOver z p (schemeHomOverComp t j)) ↔
    IsOpenImmersion (graphOver z p t) := by
  let i := pullback.map z s z b (𝟙 Z) j.val (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans j.property.symm)
  have : IsOpenImmersion i :=
    MorphismProperty.pullbackMap (P := @IsOpenImmersion) (IsOpenImmersion.of_isIso (𝟙 Z))
      ‹IsOpenImmersion j.val› (Category.id_comp z).symm j.property.symm
  have fac : graphOver z p (schemeHomOverComp t j) = graphOver z p t ≫ i := by
    apply pullback.hom_ext <;>
      simp only [graphOver, pairOverBase, i, pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, schemeHomOverComp_coe]
  rw [fac]
  exact ⟨fun _ => IsOpenImmersion.of_comp _ i, fun _ => inferInstance⟩

/-- Change the target of a local graph by an open chart. Its generic value
is transported by functoriality in the slice. -/
private theorem moveChart (z : Z ⟶ Spec (.of R)) (p : X ⟶ Z) (x : X)
    (goal : SchemeHomOver (pullback.snd (p ≫ z) (specGenericFibreInclusion R K)) g)
    (e : SchemeHomOver (pullback.snd s (specGenericFibreInclusion R K)) g)
    (e' : SchemeHomOver (pullback.snd b (specGenericFibreInclusion R K)) g)
    (U : X.Opens) (hx : x ∈ U) (t : SchemeHomOver (U.ι ≫ p ≫ z) s)
    (ht : (genericFibreRestrict R K s _ t).val ≫ e.val =
      pullback.map (U.ι ≫ p ≫ z) (specGenericFibreInclusion R K) (p ≫ z)
        (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ goal.val)
    (v : (U : Scheme.{u}) ⟶ pullback z s)
    (h₁ : v ≫ pullback.fst z s = U.ι ≫ p) (h₂ : v ≫ pullback.snd z s = t.val)
    (D : X.Opens) (xd : x ∈ D) (du : D ≤ U) (ho : IsOpenImmersion (X.homOfLE du ≫ v))
    (V : Y.Opens) (hv : t.val.base ⟨x, hx⟩ ∈ V)
    (j : SchemeHomOver (V.ι ≫ s) b) [IsOpenImmersion j.val]
    (hj : (genericFibreRestrict R K b _ j).val ≫ e'.val =
      (genericFibreRestrict R K s (V.ι ≫ s) ⟨V.ι, rfl⟩).val ≫ e.val) :
    ∃ (W : X.Opens) (xw : x ∈ W) (a : SchemeHomOver (W.ι ≫ p ≫ z) b),
      a.val.base ⟨x, xw⟩ = j.val.base ⟨t.val.base ⟨x, hx⟩, hv⟩ ∧
      IsOpenImmersion (pullback.lift (f := z) (g := b) (W.ι ≫ p) a.val
        ((Category.assoc _ _ _).trans a.property.symm)) ∧
      (genericFibreRestrict R K b _ a).val ≫ e'.val =
        pullback.map (W.ι ≫ p ≫ z) (specGenericFibreInclusion R K) (p ≫ z)
          (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ goal.val := by
  let W := D ⊓ U.ι ''ᵁ (t.val ⁻¹ᵁ V)
  have xw : x ∈ W := ⟨xd, ⟨⟨x, hx⟩, hv, rfl⟩⟩
  have wd : W ≤ D := inf_le_left
  let k : SchemeHomOver (W.ι ≫ p ≫ z) (U.ι ≫ p ≫ z) :=
    ⟨X.homOfLE (wd.trans du), by rw [Scheme.homOfLE_ι_assoc]⟩
  have lands : Set.range (k.val ≫ t.val).base ⊆ Set.range V.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    obtain ⟨r, hr, eq⟩ := (show w ∈ (U.ι ''ᵁ (t.val ⁻¹ᵁ V) : Set _) from hw.2)
    have same : r = k.val.base ⟨w, hw⟩ := by
      change r = (X.homOfLE (wd.trans du)).base ⟨w, hw⟩
      rw [Scheme.homOfLE_apply']
      exact Subtype.ext eq
    change t.val.base (k.val.base ⟨w, hw⟩) ∈ V
    rw [← same]
    exact hr
  let l := IsOpenImmersion.lift V.ι (k.val ≫ t.val) lands
  have fac : l ≫ V.ι = k.val ≫ t.val := IsOpenImmersion.lift_fac _ _ _
  let r : SchemeHomOver (W.ι ≫ p ≫ z) (V.ι ≫ s) :=
    ⟨l, by rw [← Category.assoc, fac, Category.assoc, t.property, k.property]⟩
  refine ⟨W, xw, schemeHomOverComp r j, ?_, ?_, ?_⟩
  · change j.val (l ⟨x, xw⟩) = _
    apply congrArg j.val.base
    apply V.ι.isOpenEmbedding.injective
    change (l ≫ V.ι) ⟨x, xw⟩ = _
    rw [fac]
    change t.val ((X.homOfLE (wd.trans du)) ⟨x, xw⟩) = _
    rw [Scheme.homOfLE_apply']
    rfl
  · let a : SchemeHomOver ((W.ι ≫ p) ≫ z) (V.ι ≫ s) :=
      ⟨l, r.property.trans (Category.assoc _ _ _).symm⟩
    apply (graphChange z (W.ι ≫ p) a j).mpr
    apply (graphChange z (W.ι ≫ p) a (b := s) ⟨V.ι, rfl⟩).mp
    have comparison : graphOver z (W.ι ≫ p) (schemeHomOverComp a (f := V.ι ≫ s)
        (e := s) ⟨V.ι, rfl⟩) = X.homOfLE wd ≫ X.homOfLE du ≫ v := by
      apply pullback.hom_ext
      · simp only [graphOver, pairOverBase, pullback.lift_fst, Category.assoc, h₁,
          Scheme.homOfLE_ι_assoc]
      · simp only [graphOver, pairOverBase, pullback.lift_snd, schemeHomOverComp_coe,
          Category.assoc, h₂, Scheme.homOfLE_homOfLE_assoc]
        exact fac
    rw [comparison]
    infer_instance
  · let inc : SchemeHomOver (V.ι ≫ s) s := ⟨V.ι, rfl⟩
    let m : SchemeHomOver (U.ι ≫ p ≫ z) (p ≫ z) := ⟨U.ι, rfl⟩
    let n : SchemeHomOver (W.ι ≫ p ≫ z) (p ≫ z) := ⟨W.ι, rfl⟩
    have square : schemeHomOverComp r inc = schemeHomOverComp k t := Subtype.ext fac
    have nested : schemeHomOverComp k m = n :=
      Subtype.ext (Scheme.homOfLE_ι _ (wd.trans du))
    have original : schemeHomOverComp (genericFibreRestrict R K s _ t) e =
        schemeHomOverComp (genericFibreRestrict R K _ _ m) goal := by
      apply Subtype.ext
      rw [schemeHomOverComp_coe, schemeHomOverComp_coe, ht,
        genericFibreRestrict_coe_eq_pullbackMap (K := K) _ _ m (Category.comp_id _)
          ((Category.comp_id _).trans (Category.id_comp _).symm)]
    have chart : schemeHomOverComp (genericFibreRestrict R K b _ j) e' =
        schemeHomOverComp (genericFibreRestrict R K s _ inc) e := Subtype.ext hj
    have final : schemeHomOverComp (genericFibreRestrict R K b _ (schemeHomOverComp r j)) e' =
        schemeHomOverComp (genericFibreRestrict R K _ _ n) goal := by
      rw [genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_assoc, chart,
        ← schemeHomOverComp_assoc, ← genericFibreRestrict_schemeHomOverComp, square,
        genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_assoc, original,
        ← schemeHomOverComp_assoc, ← genericFibreRestrict_schemeHomOverComp, nested]
    have eq := congrArg Subtype.val final
    rw [schemeHomOverComp_coe, schemeHomOverComp_coe,
      genericFibreRestrict_coe_eq_pullbackMap (K := K) _ _ n (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)] at eq
    exact eq

end Transport

open NeronModelInfra renaming
 exists_n_eq_and_formallySmooth_stalk_of_isOmegaMinimal_of_genericFibreRestrict_comp_eq_mul
 → minimal_stalk_smooth

open NeronModelInfra renaming
 isFractionRing_stalk_of_genericFibreRestrict_comp_eq_mul_of_pullback_lift
 → translation_stalk_fractionRing

open AlgebraicGeometry.Smooth renaming
 snd_apply_eq_and_exists_isOpenImmersion_homOfLE_comp_of_formallySmooth_stalk
 → open_chart_of_stalk


theorem exists_translation_chart_of_minimal_representative
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (D : MinimalComponentData R K gK d ω)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.val]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).val)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).val ≫ e.val =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).val ≫ (D.C c).e.val)
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f))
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
    (U₁ : (pullback z f).Opens) (hηU₁ : η ∈ U₁) (h₁ : U₁ ≤ U₀)
    (hv : IsOpenImmersion ((pullback z f).homOfLE h₁ ≫ v))
    (hyτ : τ₀.val.base ⟨η, hηU⟩ = T.y)
    (c : D.ι) (W : T.Y.Opens) (hyW : T.y ∈ W) (ε : SchemeHomOver (W.ι ≫ T.f) (D.C c).f)
    (hε : IsOpenImmersion ε.val) (hεy : ε.val.base ⟨T.y, hyW⟩ = (D.C c).y)
    (hεchart : (genericFibreRestrict R K (D.C c).f (W.ι ≫ T.f) ε).val ≫ (D.C c).e.val =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).val ≫ T.e.val) :
    ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
      IsOpenImmersion
        (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.val
          ((Category.assoc _ _ _).trans τ.property.symm)) ∧
      (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).val =
        pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
            (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
          (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                ⟨pullback.snd z f, pullback.condition.symm⟩) e)).val := by
  let point := LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
    (schemeHomOverComp
      (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
    (schemeHomOverComp
      (genericFibreRestrict R K f (pullback.fst z f ≫ z)
        ⟨pullback.snd z f, pullback.condition.symm⟩) e)
  have atW : τ₀.val.base ⟨η, hηU⟩ ∈ W := hyτ.symm ▸ hyW
  obtain ⟨U, hU, t, center, immersion, value⟩ :=
    moveChart z (pullback.fst z f) η point T.e (D.C c).e U₀ hηU τ₀ hτ₀ v hv₁ hv₂
      U₁ hηU₁ h₁ hv W atW ε hεchart
  have atV : t.val.base ⟨η, hU⟩ ∈ V c := by
    have same : (⟨τ₀.val.base ⟨η, hηU⟩, atW⟩ : (W : Scheme.{u})) = ⟨T.y, hyW⟩ :=
      Subtype.ext hyτ
    have eq := center.trans ((congrArg ε.val.base same).trans hεy)
    exact eq.symm ▸ hyV c
  let ψ := pullback.lift (f := z) (g := (D.C c).f) (U.ι ≫ pullback.fst z f) t.val
    ((Category.assoc _ _ _).trans t.property.symm)
  have : IsOpenImmersion ψ := immersion
  have : IsOpenImmersion (j c).val := hjopen c
  obtain ⟨U', inside, a, _, chart, generic⟩ := moveChart z (pullback.fst z f) η point
    (D.C c).e e U hU t value ψ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    U hU le_rfl inferInstance (V c) atV (j c) (hjchart c)
  exact ⟨U', inside, a, chart, generic⟩

theorem exists_translation_chart_of_formallySmooth_stalk
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (D : MinimalComponentData R K gK d ω) (hD : D.IsOmegaMinimal)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.val]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).val)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).val ≫ e.val =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).val ≫ (D.C c).e.val)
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
    (hn : ∃ c : D.ι, T.n = (D.C c).n)
    (hdom : IsDomain ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))
    (hdom' : IsDomain ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)))
    (hfrac : let : Algebra ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀
      : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :=
        ((algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) (FractionRing ((U₀ :
          Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))).comp (v.stalkMap ⟨η, hηU⟩).hom).toAlgebra
      IsFractionRing ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ :
        Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)))
    (hfs : let : Algebra ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ :
      Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) := (v.stalkMap ⟨η, hηU⟩).hom.toAlgebra
      Algebra.FormallySmooth ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ :
        Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :
    ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
      IsOpenImmersion
        (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.val
          ((Category.assoc _ _ _).trans τ.property.symm)) ∧
      (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).val =
        pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
            (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
          (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                ⟨pullback.snd z f, pullback.condition.symm⟩) e)).val := by
  have : Smooth T.f := T.smooth
  have : LocallyOfFiniteType T.f := T.locallyOfFiniteType
  obtain ⟨c, W, member, j', openMap, center, compatible⟩ := hD.2 T hn
  have gen : T.y ⤳ (v ≫ pullback.snd z T.f).base ⟨η, hηU⟩ := hv₂.symm ▸ hgen
  obtain ⟨point, V', inside, small, immersion⟩ :=
    open_chart_of_stalk z f T.f η hη hmax T.y T.hy U₀ hηU v hv₁ gen hdom hdom' hfrac hfs
  refine exists_translation_chart_of_minimal_representative K LXK d ω D X f e V j hyV
    hjopen hjchart Z z uK η T U₀ hηU τ₀ hτ₀ v hv₁ hv₂ V' inside small immersion ?_
    c W member j' openMap center compatible
  exact (congrArg (fun a : (U₀ : Scheme.{u}) ⟶ T.Y => a ⟨η, hηU⟩) hv₂.symm).trans point

theorem translation_charts_of_minimal_openCover
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK) (hcomm : LXK.IsCommutative)
    (M : ModelFamily R K gK)
    (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
      QuasiCompact (M.str i))
    (hpts : M.CatchesIndexOnePoints)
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
            ⟨Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.val, by
              rw [Category.assoc, a.property, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← IsScalarTower.algebraMap_eq]⟩ x).val →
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
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).val.base) :
    (∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
        (η : ↑(pullback z f)), (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R
          → y = η) →
        ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
          IsOpenImmersion
            (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.val
              ((Category.assoc _ _ _).trans τ.property.symm)) ∧
          (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).val =
            pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).val) ∧
    (∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
        (η : ↑(pullback z f)), (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R
          → y = η) →
        ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
          IsOpenImmersion
            (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.val
              ((Category.assoc _ _ _).trans τ.property.symm)) ∧
          (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).val =
            pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩)
                    uK)).val) := by
  suffices left : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
        (η : ↑(pullback z f)), (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R
          → y = η) →
        ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
      IsOpenImmersion
        (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.val
          ((Category.assoc _ _ _).trans τ.property.symm)) ∧
      (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).val =
        pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
            (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
          (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                ⟨pullback.snd z f, pullback.condition.symm⟩) e)).val by
    refine ⟨left, ?_⟩
    intro Z z smooth compact u η closed maximal
    obtain ⟨U, inside, a, graph, value⟩ := left Z z u η closed maximal
    exact ⟨U, inside, a, graph, by rw [value, hcomm.mul_comm]⟩
  intro Z z smooth compact u η closed maximal
  let t := pullback.fst z f ≫ z
  let a : SchemeHomOver t z := ⟨pullback.fst z f, rfl⟩
  let b : SchemeHomOver t f := ⟨pullback.snd z f, pullback.condition.symm⟩
  let point := LXK.mul (pullback.snd t (specGenericFibreInclusion R K))
    (schemeHomOverComp (genericFibreRestrict R K z t a) u)
    (schemeHomOverComp (genericFibreRestrict R K f t b) e)
  obtain ⟨i, U, inside, ψ, value⟩ := exists_nhds_extension_chart_of_catchesIndexOnePoints
    K M (fun i => (hM i).2.2.1) hpts t point η closed maximal
  obtain ⟨sm, _, lft, qc⟩ := hM i
  have special : (M.str i).base (ψ.val.base ⟨η, inside⟩) = IsLocalRing.closedPoint R := by
    change (ψ.val ≫ M.str i) ⟨η, inside⟩ = _
    rw [ψ.property]
    exact closed
  obtain ⟨ξ, ⟨⟨hx, top⟩, gen⟩, _⟩ :=
    (finite_maximal_specialFibre_and_existsUnique_specializes_and_exists_opens (M.str i)).2.1
      _ special
  let C := AbelianVarieties.NOSProofs.MinimalComponentSelection.Selection.mkReading
    K hωframe (M.str i) (M.chart i) ξ hx top
  let v := pullback.lift (f := z) (g := M.str i) (U.ι ≫ pullback.fst z f) ψ.val
    ((Category.assoc _ _ _).trans ψ.property.symm)
  have first : v ≫ pullback.fst z (M.str i) = U.ι ≫ pullback.fst z f := pullback.lift_fst _ _ _
  have second : v ≫ pullback.snd z (M.str i) = ψ.val := pullback.lift_snd _ _ _
  obtain ⟨order, differential⟩ := minimal_stalk_smooth K LXK d ω hωframe hleft D hD X f e
    V j hyV hVK hjopen hjchart hcover Z z u η closed maximal C U inside ψ value v first second gen
  obtain ⟨dom, cod, field⟩ := translation_stalk_fractionRing K LXK d ω X f e Z z u η C U
    inside ψ value v first second
  exact exists_translation_chart_of_formallySmooth_stalk K LXK d ω D hD X f e V j hyV
    hjopen hjchart Z z u η closed maximal C U inside ψ value v first second gen order
    dom cod field differential

theorem exists_model_with_translation_charts
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK) (hcomm : LXK.IsCommutative)
    (M : ModelFamily R K gK) (hfin : Finite M.ι)
    (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
      QuasiCompact (M.str i))
    (hpts : M.CatchesIndexOnePoints) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
      (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK),
      Smooth f ∧ IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f ∧
      (∃ x : X, f.base x = IsLocalRing.closedPoint R) ∧ IsIso e.val ∧
      (∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
        (η : ↑(pullback z f)), (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R
          → y = η) →
        ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
          IsOpenImmersion
            (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.val
              ((Category.assoc _ _ _).trans τ.property.symm)) ∧
          (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).val =
            pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).val) ∧
      (∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
        (η : ↑(pullback z f)), (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R
          → y = η) →
        ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
          IsOpenImmersion
            (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.val
              ((Category.assoc _ _ _).trans τ.property.symm)) ∧
          (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).val =
            pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩)
                    uK)).val) := by
  obtain ⟨d, dim⟩ := LXK.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  obtain ⟨ω, frame, invariant⟩ :=
    RelativeGroupLaw.exists_isFrameOn_topDifferentials_forall_topFormMap_mul_eq gK LXK d
  obtain ⟨D, minimal⟩ := exists_minimalComponentData_isOmegaMinimal_of_catchesIndexOnePoints
    K LXK M hfin hM hpts d ω frame
  have : Finite D.ι := D.finite
  have : Nonempty D.ι := D.nonempty
  have regular (c : D.ι) : Smooth (D.C c).f ∧ IsSeparated (D.C c).f ∧
      LocallyOfFiniteType (D.C c).f ∧ QuasiCompact (D.C c).f :=
    ⟨(D.C c).smooth, D.isSeparated c, (D.C c).locallyOfFiniteType, D.quasiCompact c⟩
  obtain ⟨X, f, e, V, j, sm, sep, lft, qc, iso, inside, generic, charts, value, cover⟩ :=
    exists_model_openCover_of_forall_ne_not_exists_extension K gK
      (fun c => (D.C c).Y) (fun c => (D.C c).f) regular (fun c => (D.C c).e)
      D.isIso (fun c => (D.C c).y) (fun c => (D.C c).hy) D.hgen D.inequiv
  refine ⟨X, f, e, sm, sep, lft, qc, ?_, iso,
    translation_charts_of_minimal_openCover K LXK hcomm M hM hpts d ω frame invariant
      D minimal X f e V j inside generic charts value cover⟩
  obtain ⟨c⟩ := D.nonempty
  refine ⟨(j c).val.base ⟨(D.C c).y, inside c⟩, ?_⟩
  change ((j c).val ≫ f) ⟨(D.C c).y, inside c⟩ = _
  rw [(j c).property]
  exact (D.C c).hy

end NeronModelInfra
