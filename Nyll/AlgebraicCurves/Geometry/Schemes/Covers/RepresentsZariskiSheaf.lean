/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.PresheafOverEquivIsSheafOverTotal
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OpenImmersionPresheafOverTotal

import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Open affine charts of a relative functor of points

Glue the total sheaf once, then restrict its representing equivalence
to the slice. The maps of the affine atlas are the classifying maps
of the identity algebra homomorphisms.
-/

@[expose] public section

namespace AlgebraicGeometry.Scheme

open CategoryTheory CategoryTheory.Limits Opposite NeronModelInfra

universe u

private theorem glue_atlas {ι : Type u} (V : ι → Scheme.{u})
    (H : Sheaf Scheme.zariskiTopology (Type u))
    (a : ∀ i, yoneda.obj (V i) ⟶ H.obj)
    (ha : ∀ i, IsOpenImmersion.presheaf (a i))
    [Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc a)] :
    ∃ (X : Scheme.{u}) (e : H.obj.RepresentableBy X) (j : ∀ i, V i ⟶ X),
      (∀ i, e.homEquiv (j i) = (a i).app (op (V i)) (𝟙 _)) ∧
      (∀ i, IsOpenImmersion (j i)) ∧ (∀ x : X, ∃ i, x ∈ Set.range (j i).base) := by
  refine ⟨_, LocalRepresentability.representableBy (F := H) ha,
    LocalRepresentability.toGlued (F := H) ha, fun i => ?_, fun i => inferInstance, ?_⟩
  · exact (LocalRepresentability.yonedaGluedToSheaf_app_toGlued (F := H) ha (i := i)).trans
      (yonedaEquiv_apply _)
  · exact (LocalRepresentability.glueData (F := H) ha).ι_jointly_surjective

theorem exists_represents_of_zariskiSheaf_of_openAffineCover
    (R : Type u) [CommRing R]
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type u)
    (Fmap : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (Fmap_id : ∀ (A : Type u) [CommRing A] [Algebra R A] (s : F A), Fmap A A (AlgHom.id R A) s = s)
    (Fmap_comp : ∀ (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
      [Algebra R A] [Algebra R B]
      [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (s : F A),
      Fmap A C (ψ.comp φ) s = Fmap B C ψ (Fmap A B φ s))
    (sheaf : ∀ (A : Type u) [CommRing A] [Algebra R A] (n : ℕ) (f : Fin n → A),
      Ideal.span (Set.range f) = ⊤ →
      ∀ (B : Fin n → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Algebra R (B i)]
        [∀ i, IsScalarTower R A (B i)] [∀ i, IsLocalization.Away (f i) (B i)] (s : ∀ i, F (B i)),
      (∀ (i j : Fin n) (C : Type u) [CommRing C] [Algebra A C] [Algebra R C] [IsScalarTower R A C]
          [IsLocalization.Away (f i * f j) C] (ρ₁ : B i →ₐ[A] C) (ρ₂ : B j →ₐ[A] C),
          Fmap _ _ (ρ₁.restrictScalars R) (s i) = Fmap _ _ (ρ₂.restrictScalars R) (s j)) →
      ∃! s₀ : F A, ∀ i, Fmap _ _ (IsScalarTower.toAlgHom R A (B i)) s₀ = s i)
    (ι : Type u) (P : ι → ∀ (A : Type u) [CommRing A] [Algebra R A], F A → Prop)
    (isOpen : ∀ (i : ι) (A : Type u) [CommRing A] [Algebra R A] (s : F A),
      ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
        ∀ (B : Type u) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
          P i B (Fmap A B φ s) ↔ Set.range (PrimeSpectrum.comap φ.toRingHom) ⊆ U)
    (S : ι → Type u) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (chart : ∀ (i : ι) (A : Type u) [CommRing A] [Algebra R A],
      {s : F A // P i A s} ≃ (S i →ₐ[R] A))
    (chart_natural : ∀ (i : ι) (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : {s : F A // P i A s}) (h : P i B (Fmap A B φ s.val)),
      chart i B ⟨Fmap A B φ s.val, h⟩ = φ.comp (chart i A s))
    (cover : ∀ (K : Type u) [Field K] [Algebra R K] (s : F K), ∃ i, P i K s) :
    ∃ (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of R))
      (pt : ∀ (A : Type u) [CommRing A] [Algebra R A],
        F A ≃ {g : Spec (CommRingCat.of A) ⟶ X // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R
          A))})
      (j : ∀ i, Spec (CommRingCat.of (S i)) ⟶ X),
      (∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (s : F
        A),
          (pt B (Fmap A B φ s)).val = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A s).val) ∧
      (∀ i, IsOpenImmersion (j i)) ∧
      (∀ i, j i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R (S i)))) ∧
      (∀ y : X, ∃ i, y ∈ Set.range (j i).base) ∧
      (∀ (i : ι) (A : Type u) [CommRing A] [Algebra R A] (s : {s : F A // P i A s}),
          (pt A s.val).val = Spec.map (CommRingCat.ofHom (chart i A s).toRingHom) ≫ j i) := by
  obtain ⟨G, ev, sh, nat⟩ :=
    exists_presheaf_over_equiv_isSheaf_overTotal_of_isLocalization_away R F Fmap
      Fmap_id Fmap_comp sheaf
  obtain ⟨a, opn, onto, univ⟩ :=
    exists_isOpenImmersion_presheaf_overTotal_of_isOpen_of_chart R F Fmap Fmap_id Fmap_comp
      G ev sh nat ι P isOpen S chart chart_natural cover
  obtain ⟨X, e, j, ident, immersion, jointly⟩ :=
    glue_atlas (fun i => Spec (.of (S i))) ⟨G.overTotal, sh⟩ a opn
  let repr : G.overTotal.RepresentableBy X := e
  let base := fun (A : Type u) [CommRing A] [Algebra R A] =>
    Spec.map (CommRingCat.ofHom (algebraMap R A))
  let pt (A : Type u) [CommRing A] [Algebra R A] :
      F A ≃ SchemeHomOver (base A) repr.overTotalBase :=
    ((ev A).trans repr.ofOverTotal.homEquiv.symm).trans
      (triangleEquiv (base A) repr.overTotalBase).symm
  have pull (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : F A) : (pt B (Fmap A B φ s)).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A s).val := by
    have comm : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ base A = base B := by
      dsimp only [base]
      erw [← Spec.map_comp, ← CommRingCat.ofHom_comp, φ.comp_algebraMap]
    let u : Over.mk (base B) ⟶ Over.mk (base A) :=
      Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) comm
    have eq := repr.ofOverTotal.comp_homEquiv_symm (ev A s) u
    rw [← nat A B φ s comm] at eq
    exact congrArg (fun g : Over.mk (base B) ⟶ Over.mk repr.overTotalBase => g.left) eq.symm
  let idPt (i : ι) := (chart i (S i)).symm (AlgHom.id R (S i))
  have gives (i : ι) : (pt (S i) (idPt i).val).val = j i := by
    apply repr.homEquiv.injective
    change repr.homEquiv (repr.homEquiv.symm
      (Functor.OverTotal.ofFibre (Over.mk (base (S i))) (ev (S i) (idPt i).val))) = _
    erw [Equiv.apply_symm_apply, Functor.OverTotal.ofFibre_mk]
    exact ((ident i).trans (univ i)).symm
  refine ⟨X, repr.overTotalBase, pt, j, pull, immersion, ?_, jointly, ?_⟩
  · intro i
    rw [← gives i]
    exact (pt (S i) (idPt i).val).property
  · intro i A _ _ s
    let ψ := chart i A s
    have inside : P i A (Fmap (S i) A ψ (idPt i).val) := by
      obtain ⟨U, _, test⟩ := isOpen i (S i) (idPt i).val
      have all := (test (S i) (AlgHom.id R (S i))).mp (by
        rw [Fmap_id]
        exact (idPt i).property)
      exact (test A ψ).mpr fun x _ => all ⟨x, PrimeSpectrum.ext (Ideal.comap_id x.asIdeal)⟩
    have classify : (⟨_, inside⟩ : {s : F A // P i A s}) = s := by
      apply (chart i A).injective
      rw [chart_natural i (S i) A ψ (idPt i) inside]
      dsimp only [idPt]
      rw [Equiv.apply_symm_apply, AlgHom.comp_id]
    have natural := pull (S i) A ψ (idPt i).val
    rw [show Fmap (S i) A ψ (idPt i).val = s.val from congrArg Subtype.val classify,
      gives i] at natural
    exact natural

end AlgebraicGeometry.Scheme

attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst
  CategoryTheory.Functor.overTotal_map_fst
