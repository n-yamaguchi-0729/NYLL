/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.AffineFiniteLocallyFreeQuotient
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# The coordinate ring of a finite locally free quotient

The quotient in Stacks Tag 03BM is affine. Its coequalizer map is determined
by testing against affine schemes alone. The equalizer condition on the
specified subring supplies precisely this restricted universal property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace AffineRingRelation

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

private noncomputable def points (T : Scheme.{u}) (R : Type u) [CommRing R] :
    (R →+* Γ(T, ⊤)) ≃ (T ⟶ Spec (.of R)) where
  toFun f := ΓSpec.adjunction.homEquiv T (op (.of R)) (CommRingCat.ofHom f).op
  invFun g := ((ΓSpec.adjunction.homEquiv T (op (.of R))).symm g).unop.hom
  left_inv f := congrArg (fun g => g.unop.hom)
    ((ΓSpec.adjunction.homEquiv T (op (.of R))).symm_apply_apply (CommRingCat.ofHom f).op)
  right_inv g := by
    exact (ΓSpec.adjunction.homEquiv T (op (.of R))).apply_symm_apply g

private theorem points_map {T : Scheme.{u}} (f : B →+* Γ(T, ⊤)) (s : A →+* B) :
    points T B f ≫ Spec.map (CommRingCat.ofHom s) = points T A (f.comp s) :=
  (ΓSpec.adjunction.homEquiv_naturality_right
    (X := T) (CommRingCat.ofHom f).op (CommRingCat.ofHom s).op).symm

private theorem jointly_injective (s t : A →+* B) (hgen : s.range ⊔ t.range = ⊤)
    {T : Scheme.{u}} (a b : T ⟶ Spec (.of B))
    (hs : a ≫ Spec.map (CommRingCat.ofHom s) = b ≫ Spec.map (CommRingCat.ofHom s))
    (ht : a ≫ Spec.map (CommRingCat.ofHom t) = b ≫ Spec.map (CommRingCat.ofHom t)) :
    a = b := by
  obtain ⟨f, rfl⟩ := (points T B).surjective a
  obtain ⟨g, rfl⟩ := (points T B).surjective b
  rw [points_map, points_map, (points T A).injective.eq_iff] at hs ht
  have h : s.range ⊔ t.range ≤ f.eqLocus g := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun hs x
    · rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun ht x
  rw [hgen] at h
  exact congrArg (points T B) (RingHom.ext fun x => h (show x ∈ (⊤ : Subring B) from trivial))

private theorem on_points (s t : A →+* B) (T : Scheme.{u})
    (h : _root_.Equivalence fun x y : A →+* Γ(T, ⊤) =>
      ∃ φ : B →+* Γ(T, ⊤), φ.comp s = x ∧ φ.comp t = y) :
    _root_.Equivalence fun x y : T ⟶ Spec (.of A) =>
      ∃ φ : T ⟶ Spec (.of B), φ ≫ Spec.map (CommRingCat.ofHom s) = x ∧
        φ ≫ Spec.map (CommRingCat.ofHom t) = y := by
  have rel (x y : T ⟶ Spec (.of A)) :
      (∃ φ : T ⟶ Spec (.of B), φ ≫ Spec.map (CommRingCat.ofHom s) = x ∧
        φ ≫ Spec.map (CommRingCat.ofHom t) = y) ↔
      ∃ f : B →+* Γ(T, ⊤), f.comp s = (points T A).symm x ∧
        f.comp t = (points T A).symm y := by
    constructor
    · rintro ⟨φ, hs, ht⟩
      obtain ⟨f, rfl⟩ := (points T B).surjective φ
      rw [points_map] at hs ht
      exact ⟨f, (points T A).eq_symm_apply.mpr hs, (points T A).eq_symm_apply.mpr ht⟩
    · rintro ⟨f, hs, ht⟩
      refine ⟨points T B f, ?_, ?_⟩
      · rw [points_map, hs, Equiv.apply_symm_apply]
      · rw [points_map, ht, Equiv.apply_symm_apply]
  exact ⟨fun x => (rel x x).mpr (h.refl _),
    fun {x y} w => (rel y x).mpr (h.symm ((rel x y).mp w)),
    fun {x y z} v w => (rel x z).mpr (h.trans ((rel x y).mp v) ((rel y z).mp w))⟩

private theorem finite_map (s : A →+* B)
    (hs : let _ : Algebra A B := s.toAlgebra; Module.Finite A B)
    (hp : let _ : Algebra A B := s.toAlgebra; Module.Projective A B) :
    IsFinite (Spec.map (CommRingCat.ofHom s)) ∧ Flat (Spec.map (CommRingCat.ofHom s)) ∧
      LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom s)) := by
  let _ : Algebra A B := s.toAlgebra
  have : Module.Finite A B := hs
  have : Module.Projective A B := hp
  have : Module.FinitePresentation A B := Module.finitePresentation_of_projective A B
  have hf : (algebraMap A B).Finite := RingHom.finite_algebraMap.mpr inferInstance
  have hflat : (algebraMap A B).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have hfp : (algebraMap A B).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr inferInstance
  exact ⟨(IsFinite.SpecMap_iff _).mpr hf, Flat.SpecMap_iff.mpr hflat,
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr hfp⟩

private theorem cancel {R : Type u} [CommRing R] (i : C →+* A) (hi : Function.Injective i)
    {a b : Spec (.of C) ⟶ Spec (.of R)}
    (e : Spec.map (CommRingCat.ofHom i) ≫ a = Spec.map (CommRingCat.ofHom i) ≫ b) :
    a = b := by
  obtain ⟨f, rfl⟩ := Spec.homEquivRingHom.symm.surjective a
  obtain ⟨g, rfl⟩ := Spec.homEquivRingHom.symm.surjective b
  change Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom f) =
    Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom g) at e
  rw [← Spec.map_comp, ← Spec.map_comp] at e
  have h : i.comp f = i.comp g := congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  exact congrArg Spec.homEquivRingHom.symm (RingHom.ext fun x => hi (DFunLike.congr_fun h x))

private theorem factor (s t : A →+* B) (i : C →+* A) (hi : Function.Injective i)
    (hinv : ∀ a : A, s a = t a ↔ a ∈ Set.range i)
    (Y : Scheme.{u}) [IsAffine Y] (q : Spec (.of A) ⟶ Y)
    (w : Spec.map (CommRingCat.ofHom s) ≫ q = Spec.map (CommRingCat.ofHom t) ≫ q) :
    ∃ b : Spec (.of C) ⟶ Y, Spec.map (CommRingCat.ofHom i) ≫ b = q := by
  obtain ⟨f, hf⟩ := Spec.homEquivRingHom.symm.surjective (q ≫ Y.isoSpec.hom)
  change Spec.map (CommRingCat.ofHom f) = q ≫ Y.isoSpec.hom at hf
  have e : s.comp f = t.comp f := by
    have h := congrArg (fun k => k ≫ Y.isoSpec.hom) w
    rw [Category.assoc, Category.assoc, ← hf, ← Spec.map_comp, ← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  choose l hl using fun x => (hinv (f x)).mp (DFunLike.congr_fun e x)
  let g : Γ(Y, ⊤) →+* C :=
    { toFun := l
      map_one' := hi (by rw [hl, map_one, map_one])
      map_mul' := fun x y => hi (by rw [hl, map_mul, map_mul, hl, hl])
      map_zero' := hi (by rw [hl, map_zero, map_zero])
      map_add' := fun x y => hi (by rw [hl, map_add, map_add, hl, hl]) }
  have hg : i.comp g = f := RingHom.ext hl
  refine ⟨Spec.map (CommRingCat.ofHom g) ≫ Y.isoSpec.inv, ?_⟩
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hg, hf, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

theorem _root_.RingHom.isPushout_eqLocus_of_finiteLocallyFree_equivalenceRelation
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra C A]
    (s t : A →+* B)
    (hs : let _ : Algebra A B := s.toAlgebra; Module.Finite A B)
    (hs' : let _ : Algebra A B := s.toAlgebra; Module.Projective A B)
    (ht : let _ : Algebra A B := t.toAlgebra; Module.Finite A B)
    (ht' : let _ : Algebra A B := t.toAlgebra; Module.Projective A B)
    (hgen : s.range ⊔ t.range = ⊤)
    (hequiv : ∀ (T : Type u) [CommRing T],
      _root_.Equivalence fun x y : A →+* T => ∃ φ : B →+* T, φ.comp s = x ∧ φ.comp t = y)
    (hinj : Function.Injective (algebraMap C A))
    (hinv : ∀ a : A, s a = t a ↔ a ∈ Set.range (algebraMap C A)) :
    Module.Finite C A ∧ Module.Projective C A ∧ Module.FaithfullyFlat C A ∧
      IsPushout (CommRingCat.ofHom (algebraMap C A)) (CommRingCat.ofHom (algebraMap C A))
        (CommRingCat.ofHom s) (CommRingCat.ofHom t) := by
  obtain ⟨fs, gs, ps⟩ := finite_map s hs hs'
  obtain ⟨ft, gt, pt⟩ := finite_map t ht ht'
  obtain ⟨Y, hY, q, w, fq, gq, pq, sq, pair, ⟨hq⟩⟩ :=
    Scheme.exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation
      (Spec.map (CommRingCat.ofHom s)) (Spec.map (CommRingCat.ofHom t))
      (jointly_injective s t hgen) (fun T => on_points s t T (hequiv Γ(T, ⊤)))
  let i := CommRingCat.ofHom (algebraMap C A)
  have hi : Spec.map (CommRingCat.ofHom s) ≫ Spec.map i =
      Spec.map (CommRingCat.ofHom t) ≫ Spec.map i := by
    have h : s.comp (algebraMap C A) = t.comp (algebraMap C A) :=
      RingHom.ext fun x => (hinv _).mpr ⟨x, rfl⟩
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h
  obtain ⟨a, ha⟩ := Cofork.IsColimit.desc' hq (Spec.map i) hi
  change q ≫ a = Spec.map i at ha
  obtain ⟨b, hb⟩ := factor s t (algebraMap C A) hinj hinv Y q w
  change Spec.map i ≫ b = q at hb
  have : IsIso a := by
    refine ⟨⟨b, Cofork.IsColimit.hom_ext hq ?_, cancel (algebraMap C A) hinj ?_⟩⟩
    · change q ≫ (a ≫ b) = q ≫ 𝟙 _
      rw [← Category.assoc, ha, hb, Category.comp_id]
    · change Spec.map i ≫ (b ≫ a) = Spec.map i ≫ 𝟙 _
      rw [← Category.assoc, hb, ha, Category.comp_id]
  have hf : IsFinite (Spec.map i) := ha ▸ (inferInstance : IsFinite (q ≫ a))
  have hp : LocallyOfFinitePresentation (Spec.map i) :=
    ha ▸ (inferInstance : LocallyOfFinitePresentation (q ≫ a))
  have hff : Flat (Spec.map i) ∧ Surjective (Spec.map i) := by
    rw [← ha]
    exact ⟨inferInstance, inferInstance⟩
  have : Module.Finite C A := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff i).mp hf)
  have : Algebra.FinitePresentation C A := RingHom.finitePresentation_algebraMap.mp
    ((LocallyOfFinitePresentation.SpecMap_iff i).mp hp)
  have : Module.FinitePresentation C A :=
    Module.FinitePresentation.of_finite_of_finitePresentation C A
  have ff : Module.FaithfullyFlat C A :=
    RingHom.faithfullyFlat_algebraMap_iff.mp ((flat_and_surjective_SpecMap_iff i).mp hff)
  refine ⟨inferInstance, Module.Flat.projective_of_finitePresentation, ff, ?_⟩
  have hk : IsKernelPair (Spec.map i) (Spec.map (CommRingCat.ofHom s))
      (Spec.map (CommRingCat.ofHom t)) := by
    rw [← ha]
    exact IsKernelPair.comp_of_mono pair
  exact (isPushout_appTop_of_isPullback hk).of_iso'
    (Scheme.ΓSpecIso (.of C)).symm (Scheme.ΓSpecIso (.of A)).symm
    (Scheme.ΓSpecIso (.of A)).symm (Scheme.ΓSpecIso (.of B)).symm
    (Scheme.ΓSpecIso_inv_naturality i).symm (Scheme.ΓSpecIso_inv_naturality i).symm
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom s)).symm
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom t)).symm

end AffineRingRelation
