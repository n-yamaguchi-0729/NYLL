/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeDoubledLineRepresentable
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.AlgebraicGeometry.EffectiveEpi
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Topology.Sober
public import Nyll.AbelianVarieties.Geometry.Extensions
public import Nyll.AbelianVarieties.Geometry.Quotients.Neighborhoods
public import Nyll.AbelianVarieties.NeronModels.DenseOpens
public import Nyll.AbelianVarieties.NeronModels.Density
public import Nyll.AbelianVarieties.NeronModels.EtaleNeighborhoods
public import Nyll.AbelianVarieties.NeronModels.GenericFibre
public import Nyll.AbelianVarieties.NeronModels.Multiplication
public import Nyll.AbelianVarieties.NeronModels.OpenExtensions
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget
import StacksFrontier.Topology.Sober.Generization
public import StacksFrontier.AlgebraicGeometry.Descent.ProperFpqcLocalAtTarget
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Descent.DescentAction
public import Nyll.AlgebraicCurves.Geometry.Descent.FiniteFaithfullyFlat
public import Nyll.AlgebraicCurves.Geometry.Descent.RepresentableMatching
public import Nyll.SchemeTheory.RingTheory.Henselian.ModuleFinite
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
import Nyll.SchemeTheory.BaseChange.SchemeHomOver

/-!
# Étale descent of relative group models

Construct a descent action after a finite étale base change, descend the group
law and its open chart, and retain the comparison with the generic fibre.
-/

noncomputable section

namespace AbelianVarieties.NOSProofs.EffectiveGroupDescent.DescentPoints
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
  (specGenericFibreInclusion_ne_closedPoint MulRel mulRel_of_display)
open AbelianVarieties.NOSProofs.EtaleTranslationPieces.TranslationPiece (bS)

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

theorem cover [Module.FaithfullyFlat R S] :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) (bS R S) := by
  obtain ⟨flat, surj⟩ := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap R S))).mpr (by
      change (algebraMap R S).FaithfullyFlat
      exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  exact ⟨⟨surj, flat⟩, inferInstance⟩

scoped instance [Module.FaithfullyFlat R S] : Flat (bS R S) := (cover (R := R) (S := S)).1.2
scoped instance [Module.FaithfullyFlat R S] : Surjective (bS R S) := (cover (R := R) (S := S)).1.1

scoped instance [Algebra.Etale R S] : Etale (bS R S) := by
  refine HasRingHomProperty.Spec_iff.mpr ?_
  change RingHom.Etale (algebraMap R S)
  rw [RingHom.etale_algebraMap]
  infer_instance

theorem closed (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [Module.Finite R S] (p : Spec (.of S)) :
    bS R S p = IsLocalRing.closedPoint R ↔ p = IsLocalRing.closedPoint S := by
  let q : PrimeSpectrum S := p
  constructor
  · intro h
    have top : (q.asIdeal.under R).IsMaximal := by
      change (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.IsMaximal
      rw [show PrimeSpectrum.comap (algebraMap R S) q = IsLocalRing.closedPoint R from h]
      exact IsLocalRing.maximalIdeal.isMaximal _
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) q.asIdeal top))
  · rintro rfl
    have : (IsLocalRing.closedPoint S).asIdeal.IsMaximal := IsLocalRing.maximalIdeal.isMaximal S
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R)
        (IsLocalRing.closedPoint S).asIdeal))

variable {B Y T : Scheme.{u}} {g : B ⟶ Spec (.of R)} {y : Y ⟶ Spec (.of S)}

section
variable {s : Spec (.of S) ⟶ Spec (.of R)}

/-- Base change the comparison, regarding both schemes as schemes over R. -/
def front (s : Spec (.of S) ⟶ Spec (.of R)) {t : T ⟶ Spec (.of R)}
    (i : SchemeHomOver (pullback.snd t s) y) :=
  fibreRestrictAlong s (y ≫ s) (pullback.snd t s ≫ s)
    ⟨i.val, by rw [← Category.assoc, i.property]⟩

omit [Algebra R S] in
theorem front_eq {t : T ⟶ Spec (.of R)} (i : SchemeHomOver (pullback.snd t s) y) :
    (front s i).val = pullback.map _ _ _ _ i.val (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, ← Category.assoc, i.property])
      (by rw [Category.comp_id, Category.id_comp]) :=
  fibreRestrictAlong_coe_eq_pullbackMap s _ _ _ _ _

def carry (act : pullback (y ≫ s) s ⟶ Y) («over» : act ≫ y = pullback.snd _ _)
    (v u : T ⟶ Spec (.of S)) (h : u ≫ s = v ≫ s) (x : SchemeHomOver u y) : SchemeHomOver v y :=
  ⟨pullback.lift (f := y ≫ s) (g := s) x.val v (by rw [← Category.assoc, x.property, h]) ≫ act,
    by rw [Category.assoc, «over», pullback.lift_snd]⟩

variable (A : DescentAction s y)

def MulCompatible (L : RelativeGroupLaw S y) : Prop :=
  ∀ {W : Scheme.{u}} (v u : W ⟶ Spec (.of S)) (h : u ≫ s = v ≫ s) (a b : SchemeHomOver u y),
    carry A.act A.act_comp v u h (L.mul u a b) =
      L.mul v (carry A.act A.act_comp v u h a) (carry A.act A.act_comp v u h b)

def Matches {t : T ⟶ Spec (.of R)} (z : SchemeHomOver (pullback.snd t s) y) : Prop :=
  (front s z).val ≫ A.act = DescentAction.flipMap s t ≫ z.val

/-- The group on matching points is the equalizer of two homomorphisms. -/
@[instance_reducible]
def matchingGroup {L : RelativeGroupLaw S y} (mul : MulCompatible A L) (t : T ⟶ Spec (.of R)) :
    Group {z : SchemeHomOver (pullback.snd t s) y // Matches A z} := by
  let p := pullback.snd t s
  let a := pullback.fst (p ≫ s) s
  let b := DescentAction.flipMap s t
  let u := a ≫ p
  let v := pullback.snd (p ≫ s) s
  have h : u ≫ s = v ≫ s := (Category.assoc _ _ _).trans pullback.condition
  let _ := L.pointGroup p
  let _ := L.pointGroup u
  let _ := L.pointGroup v
  let changeBase : SchemeHomOver u y →* SchemeHomOver v y :=
    MonoidHom.mk' (carry A.act A.act_comp v u h) (mul v u h)
  let left := changeBase.comp (L.restrictionHom p u a rfl)
  let right := L.restrictionHom p v b (DescentAction.flipMap_snd _ _)
  have eq : {z : SchemeHomOver p y | Matches A z} = (left.eqLocus right : Set _) := by
    apply Set.ext
    intro z
    change Matches A z ↔ left z = right z
    rw [Subtype.ext_iff]
    change Matches A z ↔ pullback.lift (f := y ≫ s) (g := s) (a ≫ z.val) v
      (by rw [Category.assoc, ← Category.assoc z.val, z.property, ← Category.assoc]; exact h) ≫
      A.act = b ≫ z.val
    have same : ∀ e, pullback.lift (f := y ≫ s) (g := s) (a ≫ z.val) v e = (front s z).val := by
      intro e
      apply pullback.hom_ext
      · rw [pullback.lift_fst, front, fibreRestrictAlong_coe_comp_fst]
      · rw [pullback.lift_snd, (front s z).property]
    simp only [same, Matches, b]
  let H := (left.eqLocus right).copy {z | Matches A z} eq
  exact (inferInstance : Group H)

end

section
variable [Module.FaithfullyFlat R S]
  {A : DescentAction (bS R S) y} (e : pullback g (bS R S) ≅ Y)
  (he : e.hom ≫ y = pullback.snd g (bS R S))
  (compat : DescentAction.eRel (bS R S) y g e he ≫ A.act =
    DescentAction.flipMap (bS R S) g ≫ e.hom)

omit [Module.FaithfullyFlat R S] in
include compat in
/-- A point on the cover is matching precisely when its projection to the
descended scheme is constant on the kernel pair of the test cover. -/
theorem pointCriterion {t : T ⟶ Spec (.of R)}
    (z : SchemeHomOver (pullback.snd t (bS R S)) y) :
    Matches A z ↔
      pullback.fst (pullback.snd t (bS R S) ≫ bS R S) (bS R S) ≫ z.val ≫ e.inv ≫
        pullback.fst g (bS R S) =
      DescentAction.flipMap (bS R S) t ≫ z.val ≫ e.inv ≫ pullback.fst g (bS R S) := by
  let s := bS R S
  let r := e.inv ≫ pullback.fst g s
  have inv : e.inv ≫ pullback.snd g s = y := by rw [← he, Iso.inv_hom_id_assoc]
  let j : SchemeHomOver (pullback.snd g s) y := ⟨e.hom, he⟩
  have : IsIso (front s j).val :=
    (fibreRestrictAlong_cartesian s (y ≫ s) (pullback.snd g s ≫ s)
      ⟨e.hom, by rw [← Category.assoc, he]⟩).isIso_fst_of_isIso
  have erase : A.act ≫ r = pullback.fst (y ≫ s) s ≫ r := by
    rw [← cancel_epi (front s j).val]
    have square : (front s j).val ≫ A.act = DescentAction.flipMap s g ≫ e.hom := by
      rw [front_eq]
      exact compat
    rw [reassoc_of% square, front, fibreRestrictAlong_coe_comp_fst_assoc]
    change DescentAction.flipMap s g ≫ e.hom ≫ e.inv ≫ pullback.fst g s =
      pullback.fst _ _ ≫ e.hom ≫ e.inv ≫ pullback.fst g s
    rw [Iso.hom_inv_id_assoc, DescentAction.flipMap_fst]
  have proj : ((front s z).val ≫ A.act) ≫ r =
      pullback.fst _ _ ≫ z.val ≫ r := by
    rw [Category.assoc, erase, front, fibreRestrictAlong_coe_comp_fst_assoc]
  constructor
  · intro h
    exact proj.symm.trans ((congrArg (· ≫ r) h).trans (Category.assoc _ _ _))
  · intro h
    unfold Matches
    rw [← cancel_mono e.inv]
    apply pullback.hom_ext
    · rw [Category.assoc _ e.inv, Category.assoc _ e.inv, proj, Category.assoc]
      exact h
    · rw [Category.assoc _ e.inv, Category.assoc _ e.inv, inv, Category.assoc, A.act_comp,
        (front s z).property, Category.assoc, z.property, DescentAction.flipMap_snd]

def up {t : T ⟶ Spec (.of R)} (x : SchemeHomOver t g) :=
  NeronModelInfra.schemeHomOverComp (fibreRestrictAlong (bS R S) g t x)
    (⟨e.hom, he⟩ : SchemeHomOver (pullback.snd g (bS R S)) y)

omit [Module.FaithfullyFlat R S] in
theorem up_comp {X : Scheme.{u}} {t : T ⟶ Spec (.of R)} {f : X ⟶ Spec (.of R)}
    (i : SchemeHomOver t f) (x : SchemeHomOver f g) :
    up e he (NeronModelInfra.schemeHomOverComp i x) =
      NeronModelInfra.schemeHomOverComp (fibreRestrictAlong (bS R S) f t i) (up e he x) := by
  simp only [up, fibreRestrictAlong_schemeHomOverComp, NeronModelInfra.schemeHomOverComp_assoc]

omit [Module.FaithfullyFlat R S] in
theorem forget_up {t : T ⟶ Spec (.of R)} (x : SchemeHomOver t g) :
    (up e he x).val ≫ e.inv ≫ pullback.fst g (bS R S) = pullback.fst t (bS R S) ≫ x.val := by
  rw [up, NeronModelInfra.schemeHomOverComp_coe, Category.assoc, Iso.hom_inv_id_assoc,
    fibreRestrictAlong_coe_comp_fst]

theorem reflects (t : T ⟶ Spec (.of R)) : Function.Injective (up e he (t := t)) := by
  intro x a eq
  apply Subtype.ext
  rw [← cancel_epi (pullback.fst t (bS R S)), ← forget_up e he, ← forget_up e he, eq]

def sections (t : T ⟶ Spec (.of R)) :
    SchemeHomOver t g ≃ {z : SchemeHomOver (pullback.snd t (bS R S)) y // Matches A z} := by
  let s := bS R S
  let p := pullback.fst t s
  let q := pullback.snd t s
  let a := pullback.fst (q ≫ s) s
  let b := DescentAction.flipMap s t
  have kernel : IsPullback a b p p := by
    apply IsPullback.flip
    refine IsPullback.of_right ?_ (DescentAction.flipMap_fst s t)
      (IsPullback.of_hasPullback t s).flip
    rw [DescentAction.flipMap_snd, pullback.condition]
    exact (IsPullback.of_hasPullback _ _).flip
  have valid (x : SchemeHomOver t g) : Matches A (up e he x) := by
    rw [pointCriterion e he compat, forget_up]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.val) kernel.w).trans
      (Category.assoc _ _ _))
  refine Equiv.ofBijective (fun x => ⟨up e he x, valid x⟩)
    ⟨fun x a eq => reflects e he t (congrArg Subtype.val eq), ?_⟩
  rintro ⟨z, hz⟩
  let u := z.val ≫ e.inv ≫ pullback.fst g s
  have equal : a ≫ u = b ≫ u := (pointCriterion e he compat z).mp hz
  have descent {W : Scheme.{u}} (i j : W ⟶ pullback t s) (h : i ≫ p = j ≫ p) :
      i ≫ u = j ≫ u := by
    let d := kernel.lift i j h
    exact (show d ≫ a ≫ u = i ≫ u by rw [← Category.assoc, kernel.lift_fst]).symm.trans
      ((congrArg (d ≫ ·) equal).trans (by rw [← Category.assoc, kernel.lift_snd]))
  let x := EffectiveEpi.desc p u (fun i j h => descent i j h)
  have hx : p ≫ x = u := EffectiveEpi.fac _ _ _
  have inv : e.inv ≫ pullback.snd g s = y := by rw [← he, Iso.inv_hom_id_assoc]
  have hov : x ≫ g = t := by
    rw [← cancel_epi p, ← Category.assoc, hx]
    unfold u
    rw [Category.assoc, Category.assoc,
      pullback.condition, ← Category.assoc e.inv, inv, ← Category.assoc, z.property]
    exact pullback.condition.symm
  refine ⟨⟨x, hov⟩, Subtype.ext (Subtype.ext ?_)⟩
  change (up e he ⟨x, hov⟩).val = z.val
  rw [← cancel_mono e.inv]
  apply pullback.hom_ext
  · rw [Category.assoc, forget_up, Category.assoc]
    exact hx
  · rw [Category.assoc _ e.inv, Category.assoc _ e.inv, inv, (up e he _).property, z.property]

variable {L : RelativeGroupLaw S y} (mul : MulCompatible A L)

@[instance_reducible]
def localGroup (t : T ⟶ Spec (.of R)) : Group (SchemeHomOver t g) :=
  let _ := matchingGroup A mul t
  (sections e he compat t).group

theorem imageMul (t : T ⟶ Spec (.of R)) (x z : SchemeHomOver t g) :
    let _ := localGroup e he compat mul t
    up e he (x * z) = L.mul _ (up e he x) (up e he z) := by
  let _ := matchingGroup A mul t
  let E := sections e he compat t
  exact congrArg Subtype.val (E.apply_symm_apply (E x * E z))

def descend : RelativeGroupLaw R g :=
  RelativeGroupLaw.ofPointGroups (fun _ => localGroup e he compat mul)
    fun t t' i h x z => by
      apply reflects e he t'
      let j : SchemeHomOver t' t := ⟨i, h⟩
      let k := fibreRestrictAlong (bS R S) t t' j
      change up e he (NeronModelInfra.schemeHomOverComp j _) = _
      rw [up_comp, imageMul e he compat mul, imageMul e he compat mul]
      exact (L.mul_natural _ _ k.val k.property _ _).trans
        (congrArg₂ (L.mul _) (up_comp e he j x).symm (up_comp e he j z).symm)

include compat in
/-- Descend the chart and both coverage conditions through the same projection. -/
theorem descendChart [IsLocalRing R] [IsLocalRing S] [Module.Finite R S]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    (j : SchemeHomOver (pullback.snd f (bS R S)) y) [IsOpenImmersion j.val] (matchJ : Matches A j)
    (gen : ∀ x, y x ≠ IsLocalRing.closedPoint S → x ∈ Set.range j.val)
    (top : ∀ x, y x = IsLocalRing.closedPoint S →
      (∀ a, a ⤳ x → y a = IsLocalRing.closedPoint S → a = x) → x ∈ Set.range j.val) :
    ∃ i : SchemeHomOver f g, up e he i = j ∧ IsOpenImmersion i.val ∧
      (∀ b, g b ≠ IsLocalRing.closedPoint R → b ∈ Set.range i.val) ∧
      (∀ b, g b = IsLocalRing.closedPoint R →
        (∀ a, a ⤳ b → g a = IsLocalRing.closedPoint R → a = b) → b ∈ Set.range i.val) := by
  obtain ⟨i, hi⟩ := (sections e he compat f).surjective ⟨j, matchJ⟩
  have eq : up e he i = j := congrArg Subtype.val hi
  let s := bS R S
  let p := e.inv ≫ pullback.fst g s
  have base : p ≫ g = y ≫ s := by
    unfold p
    rw [Category.assoc, pullback.condition, ← he, Category.assoc e.hom, Iso.inv_hom_id_assoc]
  have inside (x : Y) (h : x ∈ Set.range j.val) : p x ∈ Set.range i.val := by
    obtain ⟨a, rfl⟩ := h
    refine ⟨pullback.fst f s a, ?_⟩
    have h : pullback.fst f s ≫ i.val = j.val ≫ p := by
      exact (forget_up e he i).symm.trans (congrArg (fun z => z ≫ p) (congrArg Subtype.val eq))
    exact congrArg (fun q : pullback f s ⟶ B => q a) h
  have openMap : IsOpenImmersion (fibreRestrictAlong s g f i).val := by
    apply (MorphismProperty.cancel_right_of_respectsIso @IsOpenImmersion _ e.hom).mp
    rw [show (fibreRestrictAlong s g f i).val ≫ e.hom = j.val from congrArg Subtype.val eq]
    infer_instance
  refine ⟨i, eq, MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (fibreRestrictAlong_cartesian s g f i)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ openMap, ?_, ?_⟩
  · intro b hb
    obtain ⟨x, rfl⟩ := p.surjective b
    rw [← Scheme.Hom.comp_apply, base, Scheme.Hom.comp_apply] at hb
    exact inside x (gen x (mt (closed R S _).mpr hb))
  · intro b hb max
    obtain ⟨x, rfl⟩ := p.surjective b
    rw [← Scheme.Hom.comp_apply, base, Scheme.Hom.comp_apply, closed] at hb
    obtain ⟨a, same, sp, maximal⟩ := DenseSliceLocus.exists_fibre_maximal y x
    have hit := top a (same.trans hb) (fun z hz h => maximal z (h.trans hb.symm) hz)
    have sameBase : g (p a) = IsLocalRing.closedPoint R := by
      rw [← Scheme.Hom.comp_apply, base, Scheme.Hom.comp_apply, closed, same, hb]
    exact (max _ (sp.map p.continuous) sameBase) ▸ inside a hit

end

section
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (X' : X.Opens)
  (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
  (U : (pullback f f).Opens) (hUW : U ≤ W)

theorem exists_pair_prod [IsLocalRing R]
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧
      (pullback.snd f f).base q ∈ X' ∧ m.val.base ⟨q, hUW hq⟩ ∈ X')
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (hgen : ∀ p : T, t.base p ≠
      IsLocalRing.closedPoint R)
    (a b : SchemeHomOver t (X'.ι ≫ f)) :
    ∃ (w : SchemeHomOver t (U.ι ≫ pullback.fst f f ≫ f)) (c : SchemeHomOver t (X'.ι ≫ f)),
      a.val ≫ X'.ι = w.val ≫ U.ι ≫ pullback.fst f f ∧
      b.val ≫ X'.ι = w.val ≫ U.ι ≫ pullback.snd f f ∧
      c.val ≫ X'.ι = w.val ≫ (pullback f f).homOfLE hUW ≫ m.val := by
  let inc : SchemeHomOver (X'.ι ≫ f) f := ⟨X'.ι, rfl⟩
  let p := pairOverBase (NeronModelInfra.schemeHomOverComp a inc)
    (NeronModelInfra.schemeHomOverComp b inc)
  have base : p ≫ pullback.fst f f ≫ f = t :=
    (pullback.lift_fst_assoc _ _ _ _).trans (NeronModelInfra.schemeHomOverComp a inc).property
  have lands : Set.range p ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    apply hU₁
    rw [← Scheme.Hom.comp_apply, base]
    exact hgen z
  let d := IsOpenImmersion.lift U.ι p lands
  have dp : d ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  let w : SchemeHomOver t (U.ι ≫ pullback.fst f f ≫ f) :=
    ⟨d, by rw [reassoc_of% dp, base]⟩
  let k := (pullback f f).homOfLE hUW
  have inside : Set.range (k ≫ m.val) ⊆ Set.range X'.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    exact (congrArg (fun z => m.val z ∈ X') (Scheme.homOfLE_apply' hUW u hu)).mpr
      (hU₂ u hu).2.2
  let r := IsOpenImmersion.lift X'.ι (k ≫ m.val) inside
  have hr : r ≫ X'.ι = k ≫ m.val := IsOpenImmersion.lift_fac _ _ _
  let n : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) (X'.ι ≫ f) :=
    ⟨r, by
      rw [← Category.assoc, hr, Category.assoc, m.property]
      exact Scheme.homOfLE_ι_assoc _ _ _⟩
  refine ⟨w, NeronModelInfra.schemeHomOverComp w n, ?_, ?_, ?_⟩
  · exact ((congrArg (· ≫ pullback.fst f f) dp).trans (pullback.lift_fst _ _ _)).symm.trans
      (Category.assoc _ _ _)
  · exact ((congrArg (· ≫ pullback.snd f f) dp).trans (pullback.lift_snd _ _ _)).symm.trans
      (Category.assoc _ _ _)
  · change (w.val ≫ r) ≫ X'.ι = _
    rw [Category.assoc, hr]

end

open NeronModelInfra renaming schemeHomOverComp → chain

section
variable [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

variable {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
  (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
  (hmK : (NeronModelInfra.schemeHomOverComp
      (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).val =
    pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
        (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
        (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
      (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (pullback.fst f f ≫ f)
            ⟨pullback.snd f f, pullback.condition.symm⟩) e)).val)
  (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
  (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
  (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd f
    f).base q ∈ X' ∧
    m.val.base ⟨q, hUW hq⟩ ∈ X')
  {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
  (jY : SchemeHomOver (X'.ι ≫ f) g)
  (hres : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
      (w : SchemeHomOver t (U.ι ≫ pullback.fst f f ≫ f)) (a b c : SchemeHomOver t (X'.ι ≫ f)),
    a.val ≫ X'.ι = w.val ≫ U.ι ≫ pullback.fst f f → b.val ≫ X'.ι = w.val ≫ U.ι ≫ pullback.snd f f →
    c.val ≫ X'.ι = w.val ≫ (pullback f f).homOfLE hUW ≫ m.val →
    NeronModelInfra.schemeHomOverComp c jY =
      LB.mul t (NeronModelInfra.schemeHomOverComp a jY) (NeronModelInfra.schemeHomOverComp b jY))

include hmK hU₁ hU₂ hres in
theorem respectsGeneric
    [IsIso (genericFibreRestrict R K g (X'.ι ≫ f) jY).val]
    (F : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK)
    (eq : chain (genericFibreRestrict R K g (X'.ι ≫ f) jY) F =
      chain (genericFibreRestrict R K f (X'.ι ≫ f) ⟨X'.ι, rfl⟩) e)
    {Z : Scheme.{u}} (t : Z ⟶ Spec (.of K)) (x y : SchemeHomOver t (pullback.snd g
      (specGenericFibreInclusion R K))) :
    chain ((LB.genericFibre K).mul t x y) F = LXK.mul t (chain x F) (chain y F) := by
  let s := specGenericFibreInclusion R K
  let j := genericFibreRestrict R K g (X'.ι ≫ f) jY
  let i : SchemeHomOver (X'.ι ≫ f) f := ⟨X'.ι, rfl⟩
  let down := RelativeGroupLaw.baseChangePointToBase (f := g) (t' := t) s
  have liftPoint (z : SchemeHomOver t (pullback.snd g s)) :
      ∃ a : SchemeHomOver (t ≫ s) (X'.ι ≫ f), down z = chain a jY := by
    let u : SchemeHomOver t (pullback.snd (X'.ι ≫ f) s) :=
      ⟨z.val ≫ inv j.val, by
        have hj : inv j.val ≫ pullback.snd (X'.ι ≫ f) s = pullback.snd g s :=
          (congrArg (inv j.val ≫ ·) j.property.symm).trans (IsIso.inv_hom_id_assoc _ _)
        rw [Category.assoc, hj, z.property]⟩
    have back : chain u j = z := Subtype.ext (by
      rw [NeronModelInfra.schemeHomOverComp_coe, show u.val = z.val ≫ inv j.val from rfl,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id])
    refine ⟨RelativeGroupLaw.baseChangePointToBase s u, ?_⟩
    rw [← back]
    exact RelativeGroupLaw.baseChangePointToBase_comp_genericFibreRestrict K jY u
  obtain ⟨a, ax⟩ := liftPoint x
  obtain ⟨b, by'⟩ := liftPoint y
  obtain ⟨w, c, ha, hb, hc⟩ := exists_pair_prod f X' W m U hUW hU₁ hU₂ (t ≫ s)
    (fun z => specGenericFibreInclusion_ne_closedPoint R K (t z)) a b
  let d : SchemeHomOver (t ≫ s) (W.ι ≫ pullback.fst f f ≫ f) :=
    ⟨w.val ≫ (pullback f f).homOfLE hUW, by
      rw [Category.assoc, Scheme.homOfLE_ι_assoc, w.property]⟩
  have rel : MulRel K LXK f e (chain a i) (chain b i) (chain c i) := by
    refine mulRel_of_display W m hmK d _ _ _ ?_ ?_ ?_
    · change a.val ≫ X'.ι = (w.val ≫ _) ≫ _
      rw [ha, Category.assoc, Scheme.homOfLE_ι_assoc]
    · change b.val ≫ X'.ι = (w.val ≫ _) ≫ _
      rw [hb, Category.assoc, Scheme.homOfLE_ι_assoc]
    · exact hc.trans (Category.assoc _ _ _).symm
  have cz : down ((LB.genericFibre K).mul t x y) = chain c jY := by
    unfold down at ax by' ⊢
    rw [RelativeGroupLaw.baseChange_mul, RelativeGroupLaw.baseChangePointToBase_ofBase,
      ax, by', hres _ w a b c ha hb hc]
  -- Evaluate the relation on the diagonal section of the generic test scheme.
  let k : SchemeHomOver t (pullback.snd (t ≫ s) s) :=
    ⟨pullback.lift (𝟙 _) t (Category.id_comp _), pullback.lift_snd _ _ _⟩
  have evaluate (z : SchemeHomOver t (pullback.snd g s))
      (a : SchemeHomOver (t ≫ s) (X'.ι ≫ f)) (h : down z = chain a jY) :
      chain k (chain (genericFibreRestrict R K f (t ≫ s) (chain a i)) e) = chain z F := by
    have eval : chain k (genericFibreRestrict R K g (t ≫ s) (chain a jY)) = z := by
      apply (RelativeGroupLaw.baseChangePointEquiv (f := g) s t).injective
      change RelativeGroupLaw.baseChangePointToBase s _ = down z
      rw [RelativeGroupLaw.baseChangePointToBase_comp_genericFibreRestrict, h]
      apply Subtype.ext
      simp only [NeronModelInfra.schemeHomOverComp_coe, RelativeGroupLaw.baseChangePointToBase_coe,
        k]
      erw [pullback.lift_fst, Category.id_comp]
    rw [← eval]
    simp only [genericFibreRestrict_schemeHomOverComp, NeronModelInfra.schemeHomOverComp_assoc,
      eq, i]
  unfold MulRel at rel
  rw [← evaluate _ _ cz, ← evaluate _ _ ax, ← evaluate _ _ by', rel]
  exact LXK.mul_natural _ _ k.val k.property _ _

end
end AbelianVarieties.NOSProofs.EffectiveGroupDescent.DescentPoints

namespace AbelianVarieties.NOSProofs.EffectiveGroupDescent.DescentPoints
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AbelianVarieties.NOSProofs.EtaleTranslationPieces.TranslationPiece (bS)
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
  (specGenericFibreInclusion_ne_closedPoint)
open NeronModelInfra renaming schemeHomOverComp → chain
open GoodReductionJacobian renaming schemeHomOverComp → restrictPoint

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y T : Scheme.{u}} {f : X ⟶ Spec (.of R)} {y : Y ⟶ Spec (.of S)}

section
variable [IsDomain S] [IsDiscreteValuationRing S] [IsSeparated y]

/-- Detect equality by precomposition with tests disjoint from the special fibre. -/
theorem genericTest (t : T ⟶ Spec (.of S)) [Flat t] (p q : SchemeHomOver t y)
    (h : ∀ {Z : Scheme.{u}} (i : Z ⟶ T), (∀ z, (i ≫ t) z ≠ IsLocalRing.closedPoint S) →
      i ≫ p.val = i ≫ q.val) : p = q := by
  apply genericFibreRestrict_injective_of_flat_of_isSeparated S (FractionRing S) y t
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst]
    exact h _ (fun z => by
      rw [pullback.condition]
      exact specGenericFibreInclusion_ne_closedPoint S (FractionRing S) _)
  · rw [genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd]

end

variable (j : SchemeHomOver (pullback.snd f (bS R S)) y)

section
variable [IsLocalRing R] [IsDomain S] [IsDiscreteValuationRing S] [Module.Finite R S]
  [Algebra.Etale R S] [Smooth y] [IsSeparated y] [IsOpenImmersion j.val]

/-- Extend transport directly on the open image of the pulled back chart.
Its image already contains the generic fibre and meets every special component. -/
theorem extendTransport (L : RelativeGroupLaw S y)
    (gen : ∀ x, y x ≠ IsLocalRing.closedPoint S → x ∈ Set.range j.val)
    (top : ∀ x, y x = IsLocalRing.closedPoint S →
      (∀ z, z ⤳ x → y z = IsLocalRing.closedPoint S → z = x) → x ∈ Set.range j.val) :
    ∃ a : SchemeHomOver (pullback.snd (y ≫ bS R S) (bS R S)) y,
      (front (bS R S) j).val ≫ a.val = DescentAction.flipMap (bS R S) f ≫ j.val := by
  let s := bS R S
  let p := pullback.fst (y ≫ s) s
  let t := pullback.snd (y ≫ s) s
  let k := (front s j).val
  have sq : IsPullback k (pullback.fst _ _) p j.val :=
    fibreRestrictAlong_cartesian s (y ≫ s) (pullback.snd f s ≫ s)
      ⟨j.val, by rw [← Category.assoc, j.property]⟩
  have : IsOpenImmersion k :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  let V := k.opensRange
  have member (x : ↥(pullback (y ≫ s) s)) : x ∈ V ↔ p x ∈ Set.range j.val := by
    change x ∈ Set.range k ↔ _
    simp only [Stacks.Hilbert.DoubledLine.range_fst_of_isPullback sq, Set.mem_preimage]
  have special (x : ↥(pullback (y ≫ s) s)) :
      y (p x) = IsLocalRing.closedPoint S ↔ t x = IsLocalRing.closedPoint S := by
    rw [← closed R S, ← closed R S]
    exact iff_of_eq (congrArg (· = IsLocalRing.closedPoint R)
      (congrArg (fun a : pullback (y ≫ s) s ⟶ Spec (.of R) => a x)
        (pullback.condition (f := y ≫ s) (g := s))))
  have generic (x) (h : t x ≠ IsLocalRing.closedPoint S) : x ∈ V :=
    (member x).mpr (gen _ (mt (special x).mp h))
  let F := {x : ↥(pullback (y ≫ s) s) // t x = IsLocalRing.closedPoint S}
  have : QuasiSober F := ((IsLocalRing.isClosed_singleton_closedPoint S).preimage
    t.continuous).isClosedEmbedding_subtypeVal.quasiSober
  have components : ∀ D ∈ irreducibleComponents F, ∃ x ∈ D, x.val ∈ V := by
    intro D hD
    let c : irreducibleComponents F := ⟨D, hD⟩
    let x := genericPoints.ofComponent c
    refine ⟨x.val, (genericPoints.isGenericPoint_ofComponent c).mem, (member _).mpr
      (top _ ((special _).mpr x.val.property) ?_)⟩
    intro z sp hz
    obtain ⟨w, hw, e⟩ := Flat.generalizingMap p sp
    have hw' : t w = IsLocalRing.closedPoint S := (special w).mp (e.symm ▸ hz)
    have max : (⟨w, hw'⟩ : F) = x.val :=
      TopologicalSpace.forall_specializes_eq_of_mem_genericPoints x.property _
        ((subtype_specializes_iff _ _).mpr hw)
    exact e.symm.trans (congrArg (fun a : F => p a.val) max)
  let r := DescentAction.flipMap s f ≫ j.val
  have hr : r ≫ y = k ≫ t := by
    unfold r
    rw [Category.assoc, j.property, DescentAction.flipMap_snd]
    exact (front s j).property.symm
  let v : SchemeHomOver (V.ι ≫ t) y :=
    ⟨k.isoOpensRange.inv ≫ r, by rw [Category.assoc, hr, Scheme.Hom.isoOpensRange_inv_comp_assoc]⟩
  obtain ⟨W, d, hd⟩ :=
    RelativeGroupLaw.exists_opens_diagonal_difference_extension S L t V generic components v
  obtain ⟨a, ha⟩ := RelativeGroupLaw.exists_extension_of_diagonal_difference_extension
    S L t V generic components v W d hd
  refine ⟨a, ?_⟩
  change k ≫ a.val = r
  rw [← k.isoOpensRange_hom_ι, Category.assoc, ha]
  exact k.isoOpensRange.hom_inv_id_assoc r

end

section
variable {s : Spec (.of S) ⟶ Spec (.of R)}
    (i : SchemeHomOver (pullback.snd f s) y)
    (a : SchemeHomOver (pullback.snd (y ≫ s) s) y)
    (eq : (front s i).val ≫ a.val = DescentAction.flipMap s f ≫ i.val)

omit [Algebra R S] in
include eq in
/-- Transport a chart point by replacing only its base coordinate. -/
theorem step (u : T ⟶ pullback (y ≫ s) s) (z : T ⟶ pullback f s)
    (h : u ≫ pullback.fst _ _ = z ≫ i.val) :
    ∃ z' : T ⟶ pullback f s, z' ≫ pullback.fst _ _ = z ≫ pullback.fst _ _ ∧
      z' ≫ pullback.snd _ _ = u ≫ pullback.snd _ _ ∧ u ≫ a.val = z' ≫ i.val := by
  have sq : IsPullback (front s i).val (pullback.fst _ _) (pullback.fst (y ≫ s) s) i.val :=
    fibreRestrictAlong_cartesian s (y ≫ s) (pullback.snd f s ≫ s)
      ⟨i.val, by rw [← Category.assoc, i.property]⟩
  let d := sq.lift u z h
  have du : d ≫ (front s i).val = u := sq.lift_fst _ _ _
  have dz : d ≫ pullback.fst _ _ = z := sq.lift_snd _ _ _
  refine ⟨d ≫ DescentAction.flipMap s f, ?_, ?_, ?_⟩
  · rw [Category.assoc, DescentAction.flipMap_fst, reassoc_of% dz]
  · rw [Category.assoc, DescentAction.flipMap_snd, ← du, Category.assoc, (front s i).property]
  · rw [← du, Category.assoc, eq, Category.assoc]

end

section
variable [IsDomain S] [IsDiscreteValuationRing S] [IsLocalRing R]
    [Module.Finite R S] [Algebra.Etale R S] [IsOpenImmersion j.val]
    [Smooth y] [IsSeparated y]

omit [IsLocalRing R] [Module.Finite R S] [Algebra.Etale R S] [Smooth y] [IsSeparated y] in
theorem chartLift (gen : ∀ x, y x ≠ IsLocalRing.closedPoint S → x ∈ Set.range j.val)
    (z : T ⟶ Y) (hz : ∀ x, (z ≫ y) x ≠ IsLocalRing.closedPoint S) :
    ∃ u : T ⟶ pullback f (bS R S), z = u ≫ j.val :=
  let h : Set.range z ⊆ Set.range j.val := by
    rintro _ ⟨x, rfl⟩
    exact gen _ (hz x)
  ⟨IsOpenImmersion.lift _ _ h, (IsOpenImmersion.lift_fac _ _ _).symm⟩

theorem action (L : RelativeGroupLaw S y)
    (gen : ∀ x, y x ≠ IsLocalRing.closedPoint S → x ∈ Set.range j.val)
    (top : ∀ x, y x = IsLocalRing.closedPoint S →
      (∀ z, z ⤳ x → y z = IsLocalRing.closedPoint S → z = x) → x ∈ Set.range j.val) :
    ∃ A : DescentAction (bS R S) y, Matches A j := by
  let s := bS R S
  obtain ⟨a, ha⟩ := extendTransport j L gen top
  let p := pullback.fst (y ≫ s) s
  let q := pullback.snd (y ≫ s) s
  let r := pullback.fst (q ≫ s) s
  let t := pullback.snd (q ≫ s) s
  let h := DescentAction.actMap a.val a.property
  let k := DescentAction.flipMap s (y ≫ s)
  refine ⟨⟨a.val, a.property, ?_, ?_⟩, ha⟩
  · let u := DescentAction.unitMap s y
    have hov : (u ≫ a.val) ≫ y = y := by
      rw [Category.assoc, a.property, DescentAction.unitMap_snd]
    refine congrArg Subtype.val (genericTest y ⟨u ≫ a.val, hov⟩ (schemeHomOverId y) ?_)
    intro Z d generic
    obtain ⟨z, hz⟩ := chartLift j gen d generic
    obtain ⟨z', first, second, eq⟩ := step j a ha (d ≫ u) z
      (by rw [Category.assoc, DescentAction.unitMap_fst, Category.comp_id, hz])
    have same : z' = z := by
      apply pullback.hom_ext first
      rw [second, Category.assoc, DescentAction.unitMap_snd, hz, Category.assoc, j.property]
    change d ≫ u ≫ a.val = d ≫ 𝟙 _
    rw [← Category.assoc, eq, same, Category.comp_id, hz]
  · have left : (h ≫ a.val) ≫ y = t := by
      rw [Category.assoc, a.property, DescentAction.actMap_snd]
    have right : (k ≫ a.val) ≫ y = t := by
      rw [Category.assoc, a.property, DescentAction.flipMap_snd]
    refine congrArg Subtype.val (genericTest t ⟨h ≫ a.val, left⟩ ⟨k ≫ a.val, right⟩ ?_)
    intro Z d generic
    have base : (d ≫ r ≫ p) ≫ y ≫ s = (d ≫ t) ≫ s := by
      simp only [Category.assoc, p, r, t, q, pullback.condition]
    obtain ⟨z, hz⟩ := chartLift j gen (d ≫ r ≫ p) (by
      intro x e
      apply generic x
      rw [← closed R S, ← Scheme.Hom.comp_apply, ← base, ← Category.assoc _ y,
        Scheme.Hom.comp_apply, closed]
      exact e)
    obtain ⟨b, b₁, _, eb⟩ := step j a ha (d ≫ r) z ((Category.assoc _ _ _).trans hz)
    obtain ⟨c, c₁, c₂, ec⟩ := step j a ha (d ≫ h) b
      (by rw [Category.assoc, DescentAction.actMap_fst, ← Category.assoc]; exact eb)
    obtain ⟨v, v₁, v₂, ev⟩ := step j a ha (d ≫ k) z
      (by rw [Category.assoc, DescentAction.flipMap_fst]; exact hz)
    have same : c = v := by
      apply pullback.hom_ext (c₁.trans (b₁.trans v₁.symm))
      rw [c₂, v₂, Category.assoc, Category.assoc, DescentAction.actMap_snd,
        DescentAction.flipMap_snd]
    change d ≫ h ≫ a.val = d ≫ k ≫ a.val
    rw [← Category.assoc, ← Category.assoc d k, ec, ev, same]

end

section
variable {s : Spec (.of S) ⟶ Spec (.of R)} (A : DescentAction s y)

omit [Algebra R S] in
theorem carry_natural {Z : Scheme.{u}} (d : Z ⟶ T)
    {v u : T ⟶ Spec (.of S)} {w t : Z ⟶ Spec (.of S)} (h : u ≫ s = v ≫ s)
    (hv : d ≫ v = w) (hu : d ≫ u = t) (e : t ≫ s = w ≫ s) (x : SchemeHomOver u y) :
    restrictPoint d hv (carry A.act A.act_comp v u h x) =
      carry A.act A.act_comp w t e (restrictPoint d hu x) := by
  apply Subtype.ext
  simp only [carry, GoodReductionJacobian.schemeHomOverComp_coe]
  rw [← Category.assoc]
  refine congrArg (· ≫ A.act) (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hv]

omit [Algebra R S] in
/-- It suffices to check multiplicativity on points over the generic locus.
Use the base change of the pair scheme for a single universal test. -/
theorem checkMul [IsDomain S] [IsDiscreteValuationRing S] [Smooth y] [IsSeparated y]
    [Etale s] (L : RelativeGroupLaw S y)
    (check : ∀ {Z : Scheme.{u}} (v u : Z ⟶ Spec (.of S)) (h : u ≫ s = v ≫ s)
        (x z : SchemeHomOver u y), (∀ a, v a ≠ IsLocalRing.closedPoint S) →
      carry A.act A.act_comp v u h (L.mul u x z) =
        L.mul v (carry A.act A.act_comp v u h x) (carry A.act A.act_comp v u h z)) :
    MulCompatible A L := by
  let p := pullback.fst y y ≫ y
  let d := pullback.fst (p ≫ s) s
  let v := pullback.snd (p ≫ s) s
  let u := d ≫ p
  have h : u ≫ s = v ≫ s := (Category.assoc _ _ _).trans pullback.condition
  let x : SchemeHomOver u y := ⟨d ≫ pullback.fst y y, Category.assoc _ _ _⟩
  let z : SchemeHomOver u y := ⟨d ≫ pullback.snd y y,
    (Category.assoc _ _ _).trans
      (congrArg (d ≫ ·) (pullback.condition (f := y) (g := y)).symm)⟩
  let move := carry A.act A.act_comp v u h
  have all : move (L.mul u x z) = L.mul v (move x) (move z) := by
    apply genericTest v
    intro Z i generic
    have e : (i ≫ u) ≫ s = (i ≫ v) ≫ s :=
      (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) h).trans (Category.assoc _ _ _).symm)
    have eq := check _ _ e (restrictPoint i rfl x) (restrictPoint i rfl z) generic
    have base (a : SchemeHomOver u y) :=
      carry_natural A i h (w := i ≫ v) (t := i ≫ u) rfl rfl e a
    rw [← L.mul_natural, ← base, ← base, ← base, ← L.mul_natural] at eq
    exact congrArg Subtype.val eq
  intro Z w t e a b
  have hp : pairOverBase a b ≫ p = t := by
    unfold p
    rw [pullback.lift_fst_assoc, a.property]
  let k := pullback.lift (f := p ≫ s) (g := s) (pairOverBase a b) w
    (by rw [← Category.assoc, hp, e])
  have kv : k ≫ v = w := pullback.lift_snd _ _ _
  have ku : k ≫ u = t := (pullback.lift_fst_assoc _ _ _ _).trans hp
  have first : restrictPoint k ku x = a :=
    Subtype.ext ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _))
  have second : restrictPoint k ku z = b :=
    Subtype.ext ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _))
  have eq := congrArg (restrictPoint k kv) all
  simp only [move, carry_natural A k h kv ku e, L.mul_natural, first, second] at eq
  exact eq
end

section
variable {s : Spec (.of S) ⟶ Spec (.of R)} (i : SchemeHomOver (pullback.snd f s) y)

def push {t : T ⟶ Spec (.of S)} (a : SchemeHomOver (t ≫ s) f) :=
  chain (RelativeGroupLaw.baseChangePointOfBase s a) i

omit [Algebra R S] in
theorem push_surj [IsLocalRing S] [IsOpenImmersion i.val]
    (gen : ∀ x, y x ≠ IsLocalRing.closedPoint S → x ∈ Set.range i.val)
    (t : T ⟶ Spec (.of S)) (h : ∀ z, t z ≠ IsLocalRing.closedPoint S)
    (x : SchemeHomOver t y) : ∃ a : SchemeHomOver (t ≫ s) f, push i a = x := by
  have range : Set.range x.val ⊆ Set.range i.val := by
    rintro _ ⟨z, rfl⟩
    exact gen _ (by rw [← Scheme.Hom.comp_apply, x.property]; exact h z)
  let d := IsOpenImmersion.lift i.val x.val range
  have e : d ≫ i.val = x.val := IsOpenImmersion.lift_fac _ _ _
  let v : SchemeHomOver t (pullback.snd f s) :=
    ⟨d, by rw [← i.property, ← Category.assoc, e, x.property]⟩
  refine ⟨RelativeGroupLaw.baseChangePointToBase s v, ?_⟩
  rw [push, RelativeGroupLaw.baseChangePointOfBase_toBase]
  exact Subtype.ext e

omit [Algebra R S] in
theorem carry_push (A : DescentAction s y) (h : Matches A i)
    {v u : T ⟶ Spec (.of S)} (e : u ≫ s = v ≫ s) (a : SchemeHomOver (u ≫ s) f) :
    carry A.act A.act_comp v u e (push i a) = push i (SchemeHomOver.castBase e a) := by
  let d := pullback.lift (f := y ≫ s) (g := s) (push i a).val v
    (by rw [← Category.assoc, (push i a).property, e])
  obtain ⟨z, left, right, result⟩ := step i ⟨A.act, A.act_comp⟩ h d
    (RelativeGroupLaw.baseChangePointOfBase s a).val (pullback.lift_fst _ _ _)
  apply Subtype.ext
  change d ≫ A.act = (RelativeGroupLaw.baseChangePointOfBase s _).val ≫ i.val
  rw [result]
  refine congrArg (· ≫ i.val) (pullback.hom_ext ?_ ?_)
  · simp only [left, RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst,
      SchemeHomOver.castBase_coe]
  · exact right.trans ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)

end

theorem modelProps {B : Scheme.{u}} {g : B ⟶ Spec (.of R)}
    [Module.FaithfullyFlat R S] [Smooth y] [IsSeparated y] [QuasiCompact y]
    (e : pullback g (bS R S) ≅ Y) (he : e.hom ≫ y = pullback.snd g (bS R S)) :
    Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g := by
  have : MorphismProperty.DescendsAlong (@IsSeparated : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact
  have : MorphismProperty.DescendsAlong (@QuasiCompact : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    Stacks.Descent.quasiCompact_descendsAlong_surjective_inf_flat_inf_quasiCompact
  have transfer (P : MorphismProperty Scheme.{u})
      [MorphismProperty.DescendsAlong P (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
      (h : P (e.hom ≫ y)) : P g :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := P)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (cover (R := R) (S := S)) (he ▸ h)
  have sm : Smooth g := transfer @Smooth inferInstance
  exact ⟨sm, transfer @IsSeparated inferInstance, inferInstance,
    transfer @QuasiCompact inferInstance⟩

end AbelianVarieties.NOSProofs.EffectiveGroupDescent.DescentPoints

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open AbelianVarieties.NOSProofs.EffectiveGroupDescent.DescentPoints
open scoped AbelianVarieties.NOSProofs.EffectiveGroupDescent.DescentPoints
open AbelianVarieties.NOSProofs.EtaleTranslationPieces.TranslationPiece (bS)
open NeronModelInfra renaming schemeHomOverComp → chain

universe u

/-- Complete the chart over a finite étale cover, then descend it with its generic comparison. -/
public theorem exists_groupLaw_of_dense_fibres
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hXk : ∃ x : X, f.base x = IsLocalRing.closedPoint R)
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.val]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
    (hW₁ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p ∈ W)
    (hW₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = p) →
      p ∈ W)
    (hmK : (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).val =
      pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
          (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f)
              ⟨pullback.snd f f, pullback.condition.symm⟩) e)).val)
    (hΦ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.val
        ((Category.assoc _ _ _).trans m.property.symm)))
    (hΦ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.val
        ((Category.assoc _ _ _).trans m.property.symm)).base)
    (hΨ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) m.val (W.ι ≫ pullback.snd f f)
        (m.property.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) m.val (W.ι ≫ pullback.snd f f)
        (m.property.trans (by rw [Category.assoc, pullback.condition]))).base)
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
    (hX'₁ : ∀ x : X, f.base x ≠ IsLocalRing.closedPoint R → x ∈ X')
    (hX'₂ : ∀ x : X, f.base x = IsLocalRing.closedPoint R →
      (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X')
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd f
      f).base q ∈ X' ∧
      m.val.base ⟨q, hUW hq⟩ ∈ X')
    (hU₃ : ∀ x : X, x ∈ X' →
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.val (W.ι ≫ pullback.snd f f)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))).base ''
              {w | W.ι.base w ∈ U}))
              ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.val (W.ι ≫ pullback.snd f f)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))).base ''
              {w | W.ι.base w ∈
              U}))) :
    ∃ (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (jY : SchemeHomOver (X'.ι ≫ f) g) (e' : SchemeHomOver (pullback.snd g
        (specGenericFibreInclusion R K)) gK),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧
      IsOpenImmersion jY.val ∧
      (∀ b : B, g.base b ≠ IsLocalRing.closedPoint R → b ∈ Set.range jY.val.base) ∧
      (∀ b : B, g.base b = IsLocalRing.closedPoint R →
        (∀ y : B, y ⤳ b → g.base y = IsLocalRing.closedPoint R → y = b) →
          b ∈ Set.range jY.val.base) ∧
      IsIso e'.val ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
          (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
        NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e' =
          LXK.mul t (NeronModelInfra.schemeHomOverComp x e') (NeronModelInfra.schemeHomOverComp y
            e')) ∧
      NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K g (X'.ι ≫ f) jY) e' =
        NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (X'.ι ≫ f) ⟨X'.ι, rfl⟩) e ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
          (w : SchemeHomOver t (U.ι ≫ pullback.fst f f ≫ f)) (a b c : SchemeHomOver t (X'.ι ≫ f)),
        a.val ≫ X'.ι = w.val ≫ U.ι ≫ pullback.fst f f →
        b.val ≫ X'.ι = w.val ≫ U.ι ≫ pullback.snd f f →
        c.val ≫ X'.ι = w.val ≫ (pullback f f).homOfLE hUW ≫ m.val →
        NeronModelInfra.schemeHomOverComp c jY =
          LB.mul t (NeronModelInfra.schemeHomOverComp a jY) (NeronModelInfra.schemeHomOverComp b
            jY)) := by
  obtain ⟨S, _, _, _, _, _, _, _, Y, y, j, D, n, smooth, separated, finite, compact,
      embedding, gen, top, d, d', l, l₁, l₂, r, r₁, r₂, assoc, lifts, ⟨a, sectionEq⟩, square⟩ :=
    exists_etale_translation_cover K LXK f hXk e W m hW₁ hW₂ hmK hΦ hΦ₂ hΨ hΨ₂
      X' U hUW hX'₁ hX'₂ hU₁ hU₂ hU₃
  let s := bS R S
  have special (x : Y) (h : y x = IsLocalRing.closedPoint S)
      (m : ∀ z : Y, z ⤳ x → y z = IsLocalRing.closedPoint S → z = x) :
      x ∈ Set.range j.val := top x (fun z sp eq => m z sp (eq.trans h))
  obtain ⟨L, onD⟩ :=
    exists_relativeGroupLaw_mul_eq_of_forall_dense_preimage_fibre_of_forall_mem_opens_of_section
      y D n d d' l l₁ l₂ r r₁ r₂ assoc a sectionEq j.val.opensRange
      (fun z h => top z h) square
  have agrees {T : Scheme.{u}} (t : T ⟶ Spec (.of S))
      (w : SchemeHomOver (t ≫ s) (U.ι ≫ pullback.fst f f ≫ f))
      (x z c : SchemeHomOver (t ≫ s) (X'.ι ≫ f))
      (hx : x.val ≫ X'.ι = w.val ≫ U.ι ≫ pullback.fst f f)
      (hz : z.val ≫ X'.ι = w.val ≫ U.ι ≫ pullback.snd f f)
      (hc : c.val ≫ X'.ι = w.val ≫ (pullback f f).homOfLE hUW ≫ m.val) :
      push j c = L.mul t (push j x) (push j z) := by
    obtain ⟨v, b, b', p⟩ := lifts t w x z c hx hz hc
    exact (onD t v (push j x) (push j z) (push j c) b.symm b'.symm p.symm).symm
  obtain ⟨A, matched⟩ := action j L gen special
  have compatible : MulCompatible A L := by
    apply checkMul A L
    intro T v u h x z generic
    have hov (b : T) : (u ≫ s) b ≠ IsLocalRing.closedPoint R := by
      rw [h, Scheme.Hom.comp_apply]
      exact mt (closed R S _).mp (generic b)
    have gu (b : T) : u b ≠ IsLocalRing.closedPoint S := mt (closed R S _).mpr (hov b)
    obtain ⟨p, rfl⟩ := push_surj j gen u gu x
    obtain ⟨q, rfl⟩ := push_surj j gen u gu z
    obtain ⟨w, c, hp, hq, hc⟩ := exists_pair_prod f X' W m U hUW hU₁ hU₂ _ hov p q
    rw [← agrees u w p q c hp hq hc, carry_push j A matched,
      carry_push j A matched, carry_push j A matched]
    exact agrees v (SchemeHomOver.castBase h w) _ _ _ hp hq hc
  have : HenselianLocalRing S := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := R)
  obtain ⟨B, g, E, hov, actionEq⟩ :=
    AlgebraicGeometry.DescentAction.effective_of_finiteEtale R S A
      (RelativeGroupLaw.exists_isAffineOpen_forall_mem_of_smooth_of_henselianLocalRing L)
  obtain ⟨i, ij, oi, whole, components⟩ := descendChart E hov actionEq j matched gen special
  let M := descend E hov actionEq compatible
  have onU {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
      (w : SchemeHomOver t (U.ι ≫ pullback.fst f f ≫ f))
      (x z c : SchemeHomOver t (X'.ι ≫ f))
      (hx : x.val ≫ X'.ι = w.val ≫ U.ι ≫ pullback.fst f f)
      (hz : z.val ≫ X'.ι = w.val ≫ U.ι ≫ pullback.snd f f)
      (hc : c.val ≫ X'.ι = w.val ≫ (pullback f f).homOfLE hUW ≫ m.val) :
      chain c i = M.mul t (chain x i) (chain z i) := by
    let p := pullback.fst t s
    let q := pullback.snd t s
    let base {Z : Scheme.{u}} {f₀ : Z ⟶ Spec (.of R)} (b : SchemeHomOver t f₀) :
        SchemeHomOver (q ≫ s) f₀ :=
      ⟨p ≫ b.val, by rw [Category.assoc, b.property, pullback.condition]⟩
    have comparison (b : SchemeHomOver t (X'.ι ≫ f)) :
        up E hov (chain b i) = push j (base b) := by
      rw [up_comp, ij, push]
      refine congrArg (chain · j) (Subtype.ext (pullback.hom_ext ?_ ?_))
      · rw [fibreRestrictAlong_coe_comp_fst, RelativeGroupLaw.baseChangePointOfBase_coe,
          pullback.lift_fst]
      · rw [fibreRestrictAlong_coe_comp_snd, RelativeGroupLaw.baseChangePointOfBase_coe,
          pullback.lift_snd]
    apply reflects E hov t
    have eq (b c : SchemeHomOver t g) :
        up E hov (M.mul t b c) = L.mul q (up E hov b) (up E hov c) :=
      imageMul E hov actionEq compatible t b c
    rw [eq, comparison, comparison, comparison]
    apply agrees q (base w)
    · simp only [base, Category.assoc, hx]
    · simp only [base, Category.assoc, hz]
    · simp only [base, Category.assoc, hc]
  let inc : SchemeHomOver (X'.ι ≫ f) f := ⟨X'.ι, rfl⟩
  let aK := genericFibreRestrict R K g (X'.ι ≫ f) i
  let bK := genericFibreRestrict R K f (X'.ι ≫ f) inc
  have : IsOpenImmersion inc.val := inferInstanceAs (IsOpenImmersion X'.ι)
  have : IsIso aK.val := isIso_genericFibreRestrict_of_covers_generic K i whole
  have : IsIso bK.val := isIso_genericFibreRestrict_of_covers_generic K inc
    (fun x h => ⟨⟨x, hX'₁ x h⟩, rfl⟩)
  let F : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK :=
    ⟨inv aK.val ≫ bK.val ≫ e.val, by
      rw [Category.assoc, Category.assoc, e.property, bK.property, IsIso.inv_comp_eq, aK.property]⟩
  have eq : chain aK F = chain bK e :=
    Subtype.ext (IsIso.hom_inv_id_assoc aK.val (bK.val ≫ e.val))
  obtain ⟨sm, sep, ft, qc⟩ := modelProps E hov
  exact ⟨B, g, M, i, F, sm, sep, ft, qc, oi, whole, components,
    inferInstanceAs (IsIso (inv aK.val ≫ bK.val ≫ e.val)),
    fun t => respectsGeneric LXK f e W m hmK X' U hUW hU₁ hU₂ M i onU F eq t, eq, fun t => onU t⟩

end NeronModelInfra
end
