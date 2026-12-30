/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Tactic.Choose
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeBaseChange
public import Nyll.AbelianVarieties.Geometry.Extensions
public import Nyll.AbelianVarieties.NeronModels.AbelianExtensions
public import Nyll.AbelianVarieties.NeronModels.Basic
public import Nyll.AbelianVarieties.NeronModels.GenericFibre
public import Nyll.AbelianVarieties.NeronModels.OpenExtensions
public import Nyll.AbelianVarieties.NeronModels.Uniqueness
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # The Néron mapping property from local extensions -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GoodReductionJacobian (RelativeGroupLaw AbelianSchemePropertyBundle)

namespace NeronModelInfra

/-- The inverse images of the affine charts are jointly epimorphic.
Identify each by its cartesian square instead of comparing two choices of pullback. -/
private theorem affineFibreExt {S C T X : Scheme.{u}} (c : C ⟶ S) (t : T ⟶ S)
    {a b : pullback t c ⟶ X}
    (agree : ∀ i : T.affineCover.I₀,
      (fibreRestrictAlong c t (T.affineCover.f i ≫ t) ⟨T.affineCover.f i, rfl⟩).val ≫ a =
      (fibreRestrictAlong c t (T.affineCover.f i ≫ t) ⟨T.affineCover.f i, rfl⟩).val ≫ b) :
    a = b := by
  apply Scheme.Cover.hom_ext (Precoverage.ZeroHypercover.pullback₁ (pullback.fst t c) T.affineCover)
  intro i
  let j := T.affineCover.f i
  have sq := fibreRestrictAlong_cartesian c t (j ≫ t) ⟨j, rfl⟩
  let l := sq.lift (pullback.fst (pullback.fst t c) j) (pullback.snd _ _) pullback.condition
  have eq := congrArg (fun m => l ≫ m) (agree i)
  dsimp only [l] at eq
  rw [← Category.assoc, ← Category.assoc, sq.lift_fst] at eq
  exact eq

/-- Local bijectivity gives uniqueness on arbitrary smooth overlaps, so the
unique extensions on affine charts form a matching family. -/
theorem neronUniqueExtension_of_forall_quasiCompact
    (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (h : ∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of R)), Smooth t → QuasiCompact t →
      Function.Bijective (genericFibreRestrict R K f t)) :
    NeronUniqueExtension R K f := by
  have unique {Y : Scheme.{u}} (s : Y ⟶ Spec (.of R)) [Smooth s] :
      Function.Injective (genericFibreRestrict R K f s) := by
    intro a b eq
    apply Subtype.ext
    apply Scheme.Cover.hom_ext Y.affineCover
    intro i
    let j : SchemeHomOver (Y.affineCover.f i ≫ s) s := ⟨Y.affineCover.f i, rfl⟩
    have equal : schemeHomOverComp j a = schemeHomOverComp j b := by
      apply (h _ (Y.affineCover.f i ≫ s) inferInstance inferInstance).injective
      rw [genericFibreRestrict_schemeHomOverComp, genericFibreRestrict_schemeHomOverComp, eq]
    exact congrArg Subtype.val equal
  intro T t smooth
  refine ⟨unique t, ?_⟩
  intro target
  let j (i : T.affineCover.I₀) : SchemeHomOver (T.affineCover.f i ≫ t) t :=
    ⟨T.affineCover.f i, rfl⟩
  choose a ha using fun i : T.affineCover.I₀ =>
    (h _ (T.affineCover.f i ≫ t) inferInstance inferInstance).surjective
      (schemeHomOverComp (genericFibreRestrict R K t _ (j i)) target)
  have compatible (i k : T.affineCover.I₀) :
      pullback.fst (T.affineCover.f i) (T.affineCover.f k) ≫ (a i).val =
      pullback.snd (T.affineCover.f i) (T.affineCover.f k) ≫ (a k).val := by
    let s := pullback.fst (T.affineCover.f i) (T.affineCover.f k) ≫ T.affineCover.f i ≫ t
    let l : SchemeHomOver s (T.affineCover.f i ≫ t) := ⟨pullback.fst _ _, rfl⟩
    let r : SchemeHomOver s (T.affineCover.f k ≫ t) :=
      ⟨pullback.snd _ _, (pullback.condition_assoc t).symm⟩
    have same : schemeHomOverComp l (j i) = schemeHomOverComp r (j k) :=
      Subtype.ext pullback.condition
    have agree : schemeHomOverComp l (a i) = schemeHomOverComp r (a k) := by
      apply unique s
      rw [genericFibreRestrict_schemeHomOverComp, genericFibreRestrict_schemeHomOverComp,
        ha, ha, ← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc,
        ← genericFibreRestrict_schemeHomOverComp, ← genericFibreRestrict_schemeHomOverComp, same]
    exact congrArg Subtype.val agree
  let g := Scheme.Cover.glueMorphisms T.affineCover (fun i => (a i).val) compatible
  have triangle : g ≫ f = t := by
    apply Scheme.Cover.hom_ext T.affineCover
    intro i
    simp only [g, Scheme.Cover.ι_glueMorphisms_assoc]
    exact (a i).property
  let u : SchemeHomOver t f := ⟨g, triangle⟩
  refine ⟨u, Subtype.ext (affineFibreExt (specGenericFibreInclusion R K) t ?_)⟩
  intro i
  have localEq : schemeHomOverComp (j i) u = a i :=
    Subtype.ext (Scheme.Cover.ι_glueMorphisms _ _ compatible i)
  have natural := genericFibreRestrict_schemeHomOverComp R K f t _ (j i) u
  rw [localEq, ha] at natural
  exact congrArg Subtype.val natural.symm

section Models

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Scheme.{u}} {g : B ⟶ Spec (.of R)}

/-- Separatedness takes care of uniqueness. -/
private theorem modelOfSurjections [Smooth g] [IsSeparated g] [LocallyOfFiniteType g]
    [QuasiCompact g]
    (lift : ∀ {Z : Scheme.{u}} (z : Z ⟶ Spec (.of R)) [Smooth z] [QuasiCompact z],
      Function.Surjective (genericFibreRestrict R K g z)) :
    NeronModelPropertyBundle R K g :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    neronUniqueExtension_of_forall_quasiCompact R K g fun _ z _ _ =>
      ⟨genericFibreRestrict_injective_of_flat_of_isSeparated R K g z, lift z⟩⟩

open GoodReductionJacobian.RelativeGroupLaw in
omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem fibreUnit (law : RelativeGroupLaw R g) {Z : Scheme.{u}} (z : Z ⟶ Spec (.of R)) :
    genericFibreRestrict R K g z (law.one z) =
      (law.genericFibre K).one (pullback.snd z (specGenericFibreInclusion R K)) := by
  let c := specGenericFibreInclusion R K
  apply (baseChangePointEquiv c (f := g) (pullback.snd z c)).injective
  refine Eq.trans ?_ (baseChangePointToBase_one c law (pullback.snd z c)).symm
  refine Eq.trans ?_ (law.one_natural z _ (pullback.fst z c) pullback.condition)
  exact Subtype.ext (genericFibreRestrict_coe_comp_fst R K g z (law.one z))

variable [Smooth g] [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]

/-- Extend the translated map on the product, then evaluate it along the
section pairing the identity of the test scheme with the unit of the group. -/
theorem neronModelPropertyBundle_of_forall_nhds_twist_extension
    (LB : RelativeGroupLaw R g)
    (htw : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
      (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
        (pullback.snd g (specGenericFibreInclusion R K)))
      (η : ↑(pullback z g)), (pullback.fst z g ≫ z).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback z g), y ⤳ η → (pullback.fst z g ≫ z).base y = IsLocalRing.closedPoint R
        → y = η) →
      ∃ (U : (pullback z g).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z g ≫ z) g),
        (genericFibreRestrict R K g (U.ι ≫ pullback.fst z g ≫ z) τ).val =
          pullback.map (U.ι ≫ pullback.fst z g ≫ z) (specGenericFibreInclusion R K)
              (pullback.fst z g ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z)
              (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK)
              (genericFibreRestrict R K g (pullback.fst z g ≫ z)
                ⟨pullback.snd z g, pullback.condition.symm⟩)).val) :
    NeronModelPropertyBundle R K g := by
  apply modelOfSurjections
  intro Z z smooth qc uK
  let t := pullback.fst z g ≫ z
  let p : SchemeHomOver t z := ⟨pullback.fst z g, rfl⟩
  let q : SchemeHomOver t g := ⟨pullback.snd z g, pullback.condition.symm⟩
  let c := specGenericFibreInclusion R K
  let F := LB.genericFibre K
  let left := schemeHomOverComp (genericFibreRestrict R K z t p) uK
  let right := genericFibreRestrict R K g t q
  let product := F.mul (pullback.snd t c) left right
  obtain ⟨v, hv⟩ := GoodReductionJacobian.AbelianSchemePropertyBundle.NGlue.liftFromOpen
    R K LB t product
    (exists_opens_extension_of_forall_nhds_extension R K g t product (htw Z z uK))
  let e : SchemeHomOver z t :=
    ⟨pairOverBase (schemeHomOverId z) (LB.one z), by
      change _ ≫ pullback.fst z g ≫ z = z
      rw [← Category.assoc, pairOverBase, pullback.lift_fst, schemeHomOverId_coe, Category.id_comp]⟩
  have ep : schemeHomOverComp e p = schemeHomOverId z := Subtype.ext (pullback.lift_fst _ _ _)
  have eq : schemeHomOverComp e q = LB.one z := Subtype.ext (pullback.lift_snd _ _ _)
  let j := genericFibreRestrict R K t z e
  have restrictLeft : schemeHomOverComp j left = uK := by
    dsimp only [j, left]
    rw [← schemeHomOverComp_assoc, ← genericFibreRestrict_schemeHomOverComp, ep,
      genericFibreRestrict_schemeHomOverId, schemeHomOverComp_id_left]
  have restrictRight : schemeHomOverComp j right = F.one (pullback.snd z c) := by
    dsimp only [j, right]
    rw [← genericFibreRestrict_schemeHomOverComp, eq]
    exact fibreUnit K LB z
  refine ⟨schemeHomOverComp e v, ?_⟩
  rw [genericFibreRestrict_schemeHomOverComp, hv]
  exact (F.mul_natural _ _ j.val j.property left right).trans
    ((congrArg₂ (F.mul _) restrictLeft restrictRight).trans (F.mul_one _ uK))

end Models

theorem NeronModelPropertyBundle.of_abelianSchemePropertyBundle
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : GoodReductionJacobian.AbelianSchemePropertyBundle R f) :
    NeronModelInfra.NeronModelPropertyBundle R K f := by
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  apply modelOfSurjections
  intro T t smooth compact
  exact hA.genericFibreRestrict_surjective_of_quasiCompact R K t

/-- A nonempty open immersion from a proper scheme to a separated scheme
over the same base fills a preconnected target. -/
private theorem ontoOpen {S X Y : Scheme.{u}} {x : X ⟶ S} {y : Y ⟶ S}
    [IsProper x] [IsSeparated y] [PreconnectedSpace Y]
    (j : SchemeHomOver x y) [IsOpenImmersion j.val] (p : X) : IsIso j.val := by
  have : IsProper (j.val ≫ y) := by rw [j.property]; infer_instance
  have : IsProper j.val := IsProper.of_comp _ y
  have clopen : IsClopen (Set.range j.val.base) :=
    ⟨j.val.isClosedMap.isClosed_range, j.val.isOpenEmbedding.isOpen_range⟩
  have : Epi j.val.base := by
    rw [TopCat.epi_iff_surjective, ← Set.range_eq_univ]
    exact clopen.eq_univ ⟨_, p, rfl⟩
  exact IsOpenImmersion.isIso j.val

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {B U : Scheme.{u}} {g : B ⟶ Spec (.of R)} {gU : U ⟶ Spec (.of R)}

theorem NeronModelPropertyBundle.isIso_and_abelianSchemePropertyBundle_of_isOpenImmersion
    (hN : NeronModelPropertyBundle R K g)
    [PreconnectedSpace ↥(pullback g (specGenericFibreInclusion R K))]
    (i : U ⟶ B) [IsOpenImmersion i] (hi : i ≫ g = gU)
    (hU : AbelianSchemePropertyBundle R gU) :
    IsIso i ∧ AbelianSchemePropertyBundle R g := by
  have : IsProper gU := hU.proper
  have : IsSeparated g := hN.separated
  let c := specGenericFibreInclusion R K
  let u : SchemeHomOver gU g := ⟨i, hi⟩
  let j := genericFibreRestrict R K g gU u
  have : IsOpenImmersion j.val := MorphismProperty.of_isPullback
    (fibreRestrictAlong_cartesian c g gU u).flip
      (show IsOpenImmersion u.val from ‹IsOpenImmersion i›)
  obtain ⟨law⟩ := hU.hasGroupLaw
  let sectionK := (law.genericFibre K).one (𝟙 (Spec (.of K)))
  have : IsIso j.val := ontoOpen j (sectionK.val (IsLocalRing.closedPoint K))
  have model := NeronModelPropertyBundle.of_abelianSchemePropertyBundle R K hU
  have iso : IsIso i := model.isoExtension_isIso hN (uK := j) (u := u)
    ⟨inv j.val, by rw [IsIso.inv_comp_eq, j.property]⟩
    (IsIso.hom_inv_id j.val) (IsIso.inv_hom_id j.val) rfl
  refine ⟨iso, hU.of_isPullback (g := inv i) (ι := 𝟙 (Spec (.of R))) ?_⟩
  apply IsPullback.of_horiz_isIso
  constructor
  rw [Category.comp_id, IsIso.inv_comp_eq, hi]

end NeronModelInfra
