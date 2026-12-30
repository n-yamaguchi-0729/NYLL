/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Affine.AffinizationDescent
public import Nyll.SchemeTheory.Affine.SpecFlatBaseChangeSections
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent

/-!
# Faithfully flat descent on global sections

Flat base change gives pushout squares for the actual maps on sections.
Mathlib's descent theorems then detect surjectivity and bijectivity of these maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CommRingCat

universe u

private theorem of_isPushout_of_codescendsAlong
    {P Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hPQ : RingHom.CodescendsAlong P Q)
    {R S A B : CommRingCat.{u}} {f : R ⟶ S} {g : R ⟶ A}
    {i : S ⟶ B} {j : A ⟶ B} (h : IsPushout f g i j)
    (hg : Q g.hom) (hj : P j.hom) : P f.hom := by
  let : Algebra R S := f.hom.toAlgebra
  let : Algebra R A := g.hom.toAlgebra
  let : Algebra S B := i.hom.toAlgebra
  let : Algebra A B := j.hom.toAlgebra
  let : Algebra R B := (g ≫ j).hom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S B :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w).symm
  have hAlgebra : Algebra.IsPushout R S A B :=
    CommRingCat.isPushout_iff_isPushout.mp h
  exact hPQ (R := R) (S := S) (R' := A) (S' := B) hg hj

/-- Surjectivity descends across an actual faithfully flat ring pushout. -/
theorem surjective_of_isPushout_of_faithfullyFlat
    {R S A B : CommRingCat.{u}} (f : R ⟶ S) (g : R ⟶ A)
    (i : S ⟶ B) (j : A ⟶ B) (h : IsPushout f g i j)
    (hg : g.hom.FaithfullyFlat) (hj : Function.Surjective j) :
    Function.Surjective f :=
  of_isPushout_of_codescendsAlong RingHom.FaithfullyFlat.codescendsAlong_surjective h hg hj

/-- Bijectivity descends across an actual faithfully flat ring pushout. -/
theorem bijective_of_isPushout_of_faithfullyFlat
    {R S A B : CommRingCat.{u}} {f : R ⟶ S} {g : R ⟶ A}
    {i : S ⟶ B} {j : A ⟶ B} (h : IsPushout f g i j)
    (hg : g.hom.FaithfullyFlat) (hj : Function.Bijective j) : Function.Bijective f :=
  of_isPushout_of_codescendsAlong RingHom.FaithfullyFlat.codescendsAlong_bijective h hg hj

end CommRingCat

namespace AlgebraicGeometry

universe u

/-- Bijectivity of the scalar map on sections descends along an affine faithfully flat
base change. -/
theorem bijective_appTop_of_bijective_appTop_pullback_snd_of_faithfullyFlat
    {k : Type u} [CommRing k] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
    [CompactSpace X] [QuasiSeparatedSpace X]
    (A : Type u) [CommRing A] [Algebra k A] [Module.FaithfullyFlat k A]
    (hA : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop).hom) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom := by
  have h := (isPushout_specPullbackSections (A := A) fX).flip
  exact CommRingCat.bijective_of_isPushout_of_faithfullyFlat h
    ((RingHom.faithfullyFlat_algebraMap_iff (R := k) (S := A)).mpr inferInstance) hA

/-- Surjectivity of the actual map on global sections is detected after
an affine faithfully flat base change of the common affine base. -/
theorem surjective_appTop_of_affine_faithfullyFlat_baseChange
    {Y X S T : Scheme.{u}} (h : Y ⟶ X) (f : X ⟶ S) (g : T ⟶ S)
    [IsAffine S] [IsAffine T] [QuasiCompact f] [QuasiSeparated f]
    [QuasiCompact (h ≫ f)] [QuasiSeparated (h ≫ f)] [Flat g] [Surjective g]
    (hSurjective : Function.Surjective
      (pullback.map (h ≫ f) g f g h (𝟙 T) (𝟙 S)
        (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])).appTop) :
    Function.Surjective h.appTop := by
  let t : pullback (h ≫ f) g ⟶ pullback f g :=
    pullback.map (h ≫ f) g f g h (𝟙 T) (𝟙 S)
      (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])
  have ht₁ : t ≫ pullback.fst f g = pullback.fst (h ≫ f) g ≫ h :=
    pullback.lift_fst _ _ _
  have ht₂ : t ≫ pullback.snd f g = pullback.snd (h ≫ f) g := by
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hSquare : h.appTop ≫ (pullback.fst (h ≫ f) g).appTop =
      (pullback.fst f g).appTop ≫ t.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ht₁]
  have hBottom : (pullback.snd (h ≫ f) g).appTop =
      (pullback.snd f g).appTop ≫ t.appTop := by
    rw [← Scheme.Hom.comp_appTop, ht₂]
  have hOuter := isPushout_pullback_appTop_of_flat (h ≫ f) g
  rw [Scheme.Hom.comp_appTop, hBottom] at hOuter
  have hPushout : IsPushout h.appTop (pullback.fst f g).appTop
      (pullback.fst (h ≫ f) g).appTop t.appTop :=
    hOuter.of_left hSquare (isPushout_pullback_appTop_of_flat f g)
  have hFpqc := fpqc_SpecMap_pullback_fst_appTop f g
  have hFaithful : (pullback.fst f g).appTop.hom.FaithfullyFlat :=
    (flat_and_surjective_SpecMap_iff (pullback.fst f g).appTop).mp
      ⟨hFpqc.1.2, hFpqc.1.1⟩
  exact CommRingCat.surjective_of_isPushout_of_faithfullyFlat
    h.appTop (pullback.fst f g).appTop (pullback.fst (h ≫ f) g).appTop t.appTop
    hPushout hFaithful hSurjective

end AlgebraicGeometry
