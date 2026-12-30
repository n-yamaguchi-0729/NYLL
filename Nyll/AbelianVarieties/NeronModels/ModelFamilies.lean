/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.Tactic.Ring
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.SchemeTheory.Morphisms.PropernessCriteria
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.SpanOverBaseSeparated

import Nyll.SchemeTheory.LocalGeometry.PuncturedDVR
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Adjoin.Basic
import StacksFrontier.RingTheory.Lattice.Distance

/-!
# Completing open charts and building bounded models

The span construction supplies both descent and separatedness. Its second
chart is the inverse image of the puncture, so no new closed-fibre points
are introduced. For proper schemes we construct the individual affine
models first, with the lifting property local to one chart, then use the
uniform bound to choose among them.
-/

@[expose] public section

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SchemeTheory.Properness.ValuativeBounds.AlgebraicGeometry.ProperBounded

universe u

/-- The graph inside the mixed product is a section of the projection
forgetting the target coordinate but retaining its base point. -/
private theorem closedGraphOverOpen {B S Y T : Scheme.{u}}
    (f : Y ⟶ S) (g : T ⟶ B) [IsSeparated g] (i : B ⟶ S) [IsOpenImmersion i]
    (a : pullback f i ⟶ T) (ha : a ≫ g = pullback.snd f i)
    (comm : pullback.fst f i ≫ f = a ≫ g ≫ i) :
    IsClosedImmersion (pullback.lift (pullback.fst f i) a comm) := by
  let π : pullback f (g ≫ i) ⟶ pullback f i :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
      (by rw [Category.assoc, pullback.condition])
  have : IsSeparated (π ≫ pullback.fst f i) := by
    dsimp only [π]
    rw [pullback.lift_fst]
    infer_instance
  have : IsSeparated π := IsSeparated.of_comp π (pullback.fst f i)
  let s := pullback.lift (pullback.fst f i) a comm
  have eq : s ≫ π = 𝟙 _ := by
    apply pullback.hom_ext <;>
      simp only [s, π, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.id_comp, ha]
  have : IsClosedImmersion (s ≫ π) := by rw [eq]; infer_instance
  exact IsClosedImmersion.of_comp s π

/-- Attach the whole generic fibre to a model of one of its open subschemes. -/
theorem exists_isOpenImmersion_model_isIso_genericFibre_of_isOpenImmersion_chart
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (q : SchemeHomOver (pullback.snd f
      (specGenericFibreInclusion R K)) gK) [IsOpenImmersion q.val] :
    ∃ (Y' : Scheme.{u}) (f' : Y' ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ Y') (hj : j ≫ f' = f)
      (e : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K)) gK),
      IsOpenImmersion j ∧ IsSeparated f' ∧ LocallyOfFiniteType f' ∧ QuasiCompact f' ∧ IsIso e.val ∧
      (∀ y' : Y', f'.base y' = IsLocalRing.closedPoint R → y' ∈ Set.range j.base) ∧
      schemeHomOverComp (genericFibreRestrict R K f' f ⟨j, hj⟩) e = q ∧
      (Smooth gK → Smooth f → Smooth f') := by
  let i := specGenericFibreInclusion R K
  have : IsOpenImmersion i := Scheme.isOpenImmersion_SpecMap_fractionField_of_dvr R K
  let l := pullback.fst f i
  let a := q.val
  have : IsOpenImmersion a := ‹IsOpenImmersion q.val›
  have comm : l ≫ f = a ≫ gK ≫ i := by
    rw [← Category.assoc, show a ≫ gK = pullback.snd f i from q.property]
    exact pullback.condition
  let j := SpanGlue.ι₁ l a
  let k := SpanGlue.ι₂ l a
  let p := SpanGlue.desc l a f (gK ≫ i) comm
  have hj : j ≫ p = f := SpanGlue.ι₁_desc _ _ _ _ _
  have hk : k ≫ p = gK ≫ i := SpanGlue.ι₂_desc _ _ _ _ _
  have cover := SpanGlue.ι_jointly_surjective l a
  have generic : p ⁻¹ᵁ i.opensRange = k.opensRange := by
    apply SetLike.coe_injective
    change p ⁻¹' Set.range i = Set.range k
    apply Set.Subset.antisymm
    · intro x hx
      rcases cover x with ⟨y, rfl⟩ | h
      · have hy : y ∈ Set.range (pullback.fst f i) := by
          rw [Scheme.Pullback.range_fst, ← hj]
          exact hx
        obtain ⟨w, rfl⟩ := hy
        exact ⟨a w, congrArg (fun t : pullback f i ⟶ SpanGlue.glued l a => t w)
          (SpanGlue.glue_condition l a).symm⟩
      · exact h
    · rintro _ ⟨z, rfl⟩
      exact ⟨gK z, congrArg (fun t : XK ⟶ Spec (.of R) => t z) hk.symm⟩
  have sq : IsPullback k gK p i :=
    (IsOpenImmersion.isPullback gK k i p hk generic).flip
  let e : SchemeHomOver (pullback.snd p i) gK :=
    ⟨sq.isoPullback.inv, sq.isoPullback_inv_snd⟩
  refine ⟨SpanGlue.glued l a, p, j, hj, e, inferInstance,
    SpanGlue.isSeparated_desc _ _ _ _ comm (closedGraphOverOpen f gK i a q.property comm),
    SpanGlue.locallyOfFiniteType_desc _ _ _ _ comm, ?_,
    inferInstanceAs (IsIso sq.isoPullback.inv), ?_, ?_, ?_⟩
  · have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
    have : CompactSpace XK := QuasiCompact.compactSpace_of_compactSpace gK
    have : CompactSpace (SpanGlue.glued l a) := SpanGlue.compactSpace_glued l a
    exact inferInstanceAs (QuasiCompact p)
  · intro x hx
    rcases cover x with h | ⟨z, rfl⟩
    · exact h
    have hz : p (k z) ∈ Set.range i :=
      ⟨gK z, congrArg (fun t : XK ⟶ Spec (.of R) => t z) hk.symm⟩
    have puncture : Set.range i = {t | t ≠ IsLocalRing.closedPoint R} :=
      Scheme.range_SpecMap_fractionField_of_dvr R K
    rw [puncture] at hz
    exact (hz hx).elim
  · apply Subtype.ext
    change (genericFibreRestrict R K p f ⟨j, hj⟩).val ≫ sq.isoPullback.inv = a
    rw [← cancel_mono k, Category.assoc, sq.isoPullback_inv_fst]
    unfold genericFibreRestrict
    erw [pullback.lift_fst]
    exact SpanGlue.glue_condition l a
  · intro hg hf
    have : IsZariskiLocalAtSource @Smooth.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) (SpanGlue.chartCover l a)
    rintro (_ | _)
    · change Smooth (j ≫ p)
      rwa [hj]
    · change Smooth (k ≫ p)
      rw [hk]
      infer_instance


open scoped nonZeroDivisors

/-- It suffices that the subalgebra contain nonzero scalar multiples
of generators. Its linear span over the fraction field is an algebra. -/
private theorem localization_of_scaled_generators
    {R K A : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    (B : Subalgebra R A) {s : Set A} (hs : Algebra.adjoin K s = ⊤)
    {c : R} (hc : c ≠ 0) (scaled : ∀ x ∈ s, c • x ∈ B) :
    IsLocalization (Algebra.algebraMapSubmonoid B R⁰) A := by
  have all : Algebra.adjoin K (B : Set A) = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Algebra.adjoin_le
    intro x hx
    have unit : IsUnit (algebraMap R K c) :=
      IsLocalization.map_units K (⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩ : R⁰)
    apply (Submodule.smul_mem_iff_of_isUnit (Algebra.adjoin K (B : Set A)).toSubmodule unit).mp
    rw [algebraMap_smul]
    exact Algebra.subset_adjoin (scaled x hx)
  have span : B.toSubmodule = Submodule.span R (B : Set A) := (Submodule.span_eq B.toSubmodule).symm
  apply (isLocalizedModule_iff_isLocalization (S := R⁰) (A := B) (Aₛ := A)).mp
  apply (Submodule.isLocalizedModule_subtype_iff_span_eq_top K B.toSubmodule).mpr
  change Submodule.span K (B : Set A) = ⊤
  rw [← B.adjoin_eq_span_of_eq_span K span, all]
  rfl

/-- Build the integral chart for a single affine open. The point lifting
criterion refers only to evaluations of the chosen coordinates. -/
private theorem boundedChart {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of K)) {U : X.Opens} (hU : IsAffineOpen U)
    (s : Finset Γ(X, U))
    (hs : let : Algebra K Γ(X, U) := (g.sectionsRingMap U).hom.toAlgebra
          Algebra.adjoin K (s : Set Γ(X, U)) = ⊤)
    {c : R} (hc : c ≠ 0) :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ Spec (.of R))
      (q : SchemeHomOver (pullback.snd p (specGenericFibreInclusion R K)) g),
      IsOpenImmersion q.val ∧
      (IsAffine Y ∧ IsSeparated p ∧ Flat p ∧ LocallyOfFiniteType p ∧ QuasiCompact p) ∧
      ∀ (V L : Type u) [CommRing V] [IsDomain V] [Algebra R V]
        [Field L] [Algebra V L] [IsFractionRing V L]
        [Algebra R L] [IsScalarTower R V L] [Algebra K L] [IsScalarTower R K L]
        (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) g)
        (h : ⊤ ≤ a.val ⁻¹ᵁ U),
        (∀ x ∈ s, algebraMap R L c * evalHom a.val U h x ∈ Set.range (algebraMap V L)) →
        ∃ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R V))) p,
          schemeHomOverComp (pointGenericFibre x) q = a := by
  let A := Γ(X, U)
  let : Algebra K A := (g.sectionsRingMap U).hom.toAlgebra
  let : Algebra R A := ((algebraMap K A).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := Algebra.adjoin R ((fun x : A => c • x) '' (s : Set A))
  have loc : IsLocalization (Algebra.algebraMapSubmonoid B R⁰) A :=
    localization_of_scaled_generators B hs hc fun x hx => Algebra.subset_adjoin ⟨x, hx, rfl⟩
  let p := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let j := Spec.map (CommRingCat.ofHom (algebraMap B A))
  have square : IsPullback j (Spec.map (g.sectionsRingMap U)) p
      (specGenericFibreInclusion R K) := by
    have eq : (algebraMap K A).comp (algebraMap R K) =
        (algebraMap B A).comp (algebraMap R B) :=
      (IsScalarTower.algebraMap_eq R K A).symm.trans (IsScalarTower.algebraMap_eq R B A)
    have : IsLocalization (Submonoid.map (algebraMap R B) R⁰) A := loc
    exact isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isLocalization (algebraMap R B) (algebraMap K A) eq R⁰)
  let q : SchemeHomOver (pullback.snd p (specGenericFibreInclusion R K)) g :=
    ⟨square.isoPullback.inv ≫ hU.fromSpec, by
      rw [Category.assoc, fromSpec_comp_eq g hU, square.isoPullback_inv_snd]⟩
  refine ⟨Spec (.of B), p, q,
    inferInstanceAs (IsOpenImmersion (square.isoPullback.inv ≫ hU.fromSpec)),
    ⟨inferInstance, inferInstance, ?_, ?_, inferInstance⟩, ?_⟩
  · have : Module.IsTorsionFree R A := Module.IsTorsionFree.trans_faithfulSMul R K A
    have : Module.IsTorsionFree R B := inferInstanceAs (Module.IsTorsionFree R B.toSubmodule)
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr
      (inferInstanceAs (Module.Flat R B)))
  · have fg : B.FG := Subalgebra.fg_def.mpr ⟨_, s.finite_toSet.image _, rfl⟩
    exact HasRingHomProperty.Spec_iff.mpr
      (RingHom.finiteType_algebraMap.mpr ((Subalgebra.fg_iff_finiteType B).mp fg))
  intro V L _ _ _ _ _ _ _ _ _ _ a h bound
  let φ : A →ₐ[R] L :=
    { evalHom a.val U h with
      commutes' := fun r =>
        (DFunLike.congr_fun (evalHom_comp_algK g (algebraMap K L) a.val a.property U h)
          (algebraMap R K r)).trans (IsScalarTower.algebraMap_apply R K L r).symm }
  let v := IsScalarTower.toAlgHom R V L
  have integral : B ≤ v.range.comap φ := by
    apply Algebra.adjoin_le
    rintro _ ⟨x, hx, rfl⟩
    change φ (c • x) ∈ v.range
    rw [map_smul, Algebra.smul_def]
    exact bound x hx
  let ψ := (φ.comp B.val).codRestrict v.range fun b => integral b.property
  let e := AlgEquiv.ofInjective v (IsFractionRing.injective V L)
  let χ : B →ₐ[R] V := e.symm.toAlgHom.comp ψ
  let x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R V))) p :=
    ⟨Spec.map (CommRingCat.ofHom χ.toRingHom), by
      unfold p
      rw [← Spec.map_comp]
      exact congrArg (fun r : R →+* V => Spec.map (CommRingCat.ofHom r)) χ.comp_algebraMap⟩
  refine ⟨x, Subtype.ext ?_⟩
  have lift : (pointGenericFibre (K := K) (K' := L) x).val =
      Spec.map (CommRingCat.ofHom (evalHom a.val U h)) ≫ square.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [pointGenericFibre_coe_comp_fst, Category.assoc, square.isoPullback_hom_fst]
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      ext b
      exact congrArg Subtype.val (e.apply_symm_apply (ψ b))
    · rw [pointGenericFibre_coe_comp_snd, Category.assoc, square.isoPullback_hom_snd,
        ← Spec.map_comp]
      exact congrArg (fun r : K →+* L => Spec.map (CommRingCat.ofHom r))
        (evalHom_comp_algK g (algebraMap K L) a.val a.property U h).symm
  rw [schemeHomOverComp_coe, lift, Category.assoc]
  change _ ≫ square.isoPullback.hom ≫ square.isoPullback.inv ≫ hU.fromSpec = a.val
  rw [Iso.hom_inv_id_assoc]
  exact (eq_specMap_evalHom_comp_fromSpec a.val hU h).symm

/-- A single bound on a finite affine cover gives the required family. -/
theorem exists_modelFamily_finite_catchesIndexOnePoints_of_isProper
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {AK : Scheme.{u}} (gK : AK ⟶ Spec (CommRingCat.of K)) [IsProper gK] :
    ∃ M : ModelFamily R K gK, Finite M.ι ∧
      (∀ i, IsAffine (M.X i) ∧ IsSeparated (M.str i) ∧ Flat (M.str i) ∧
        LocallyOfFiniteType (M.str i) ∧ QuasiCompact (M.str i)) ∧
      M.CatchesIndexOnePoints := by
  have : CompactSpace AK := QuasiCompact.compactSpace_of_compactSpace gK
  let C := AK.affineCover.finiteSubcover
  let U := fun i : C.I₀ => (C.f i).opensRange
  have affine (i : C.I₀) : IsAffineOpen (U i) := isAffineOpen_opensRange (C.f i)
  have generators (i : C.I₀) :
      let : Algebra K Γ(AK, U i) := (gK.sectionsRingMap (U i)).hom.toAlgebra
      ∃ s : Finset Γ(AK, U i), Algebra.adjoin K (s : Set Γ(AK, U i)) = ⊤ := by
    intro alg
    have ft : LocallyOfFiniteType (Spec.map (gK.sectionsRingMap (U i))) := by
      rw [← fromSpec_comp_eq gK (affine i)]
      infer_instance
    have : Algebra.FiniteType K Γ(AK, U i) :=
      RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp ft)
    exact this.out
  choose s hs using generators
  obtain ⟨c, hc, bound⟩ :=
    AlgebraicGeometry.exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper
      (R := R) K gK U C.iSup_opensRange s
  choose Y p q properties using fun i => boundedChart gK (affine i) (s i) (hs i) hc
  let M : ModelFamily R K gK :=
    ⟨C.I₀, Y, p, q, fun i => (properties i).1⟩
  refine ⟨M, inferInstanceAs (Finite C.I₀), fun i => (properties i).2.1, ?_⟩
  intro V _ _ _ _ _ L _ _ _ _ _ _ _ _ a
  obtain ⟨i, h, hi⟩ := bound V L a.val a.property
  exact ⟨i, (properties i).2.2 V L a h hi⟩

end NeronModelInfra
