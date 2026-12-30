/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.ClosedImmersionFactorsIff

/-! # Closed subfunctors presented on algebras over a fixed ring -/

public section

universe u v

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- A map into a closed subscheme is exactly a map to the ambient
scheme satisfying the factorization condition. -/
private theorem points_of_factorization {Y Z X S : Scheme.{u}} {A : Type v}
    {i : Z ⟶ X} [Mono i] {p : X ⟶ S} {b : Y ⟶ S}
    (e : A ≃ {g : Y ⟶ X // g ≫ p = b}) (P : A → Prop)
    (test : ∀ a, (∃ z : Y ⟶ Z, z ≫ i = (e a).val) ↔ P a) :
    ∃ f : {a // P a} ≃ {z : Y ⟶ Z // z ≫ i ≫ p = b},
      ∀ a, (f a).val ≫ i = (e a.val).val := by
  let ambient (z : {z : Y ⟶ Z // z ≫ i ≫ p = b}) :=
    (⟨z.val ≫ i, (Category.assoc _ _ _).trans z.property⟩ : {g : Y ⟶ X // g ≫ p = b})
  let read (z : {z : Y ⟶ Z // z ≫ i ≫ p = b}) : {a // P a} :=
    ⟨e.symm (ambient z), (test _).mp ⟨z.val,
      congrArg Subtype.val (e.apply_symm_apply (ambient z)).symm⟩⟩
  have bij : Function.Bijective read := by
    constructor
    · intro z w eq
      have equal : ambient z = ambient w := e.symm.injective (congrArg Subtype.val eq)
      exact Subtype.ext ((cancel_mono i).mp (congrArg Subtype.val equal))
    · rintro ⟨a, ha⟩
      obtain ⟨z, hz⟩ := (test a).mpr ha
      have over : z ≫ i ≫ p = b := by rw [← Category.assoc, hz, (e a).property]
      refine ⟨⟨z, over⟩, Subtype.ext ?_⟩
      exact e.symm_apply_eq.mpr (Subtype.ext hz)
  let inverse := Equiv.ofBijective read bij
  refine ⟨inverse.symm, fun a => ?_⟩
  have back : e.symm (ambient (inverse.symm a)) = a.val :=
    congrArg Subtype.val (inverse.apply_symm_apply a)
  exact congrArg Subtype.val (e.symm_apply_eq.mp back)

theorem exists_isClosedImmersion_represents_of_forall_exists_ideal
    (R : Type u) [CommRing R]
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type v)
    (Fmap : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of R))
    (pt : ∀ (A : Type u) [CommRing A] [Algebra R A],
      F A ≃ {g : Spec (CommRingCat.of A) ⟶ X // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R
        A))})
    (pt_natural : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : F A),
      (pt B (Fmap A B φ s)).val = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A s).val)
    (W : ∀ (A : Type u) [CommRing A] [Algebra R A], F A → Prop)
    (closed : ∀ (A : Type u) [CommRing A] [Algebra R A] (s : F A), ∃ 𝔞 : Ideal A,
      ∀ (B : Type u) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
        W B (Fmap A B φ s) ↔ ∀ a ∈ 𝔞, φ a = 0) :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ X)
      (ptZ : ∀ (A : Type u) [CommRing A] [Algebra R A],
        {s : F A // W A s} ≃
          {g : Spec (CommRingCat.of A) ⟶ Z //
            g ≫ ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))}),
      IsClosedImmersion ι ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (s : {s : F A // W A s}),
        (ptZ A s).val ≫ ι = (pt A s.val).val := by
  classical
  let Q (A : Type u) [CommRing A] (f : Spec (.of A) ⟶ X) : Prop :=
    ∃ (α : Algebra R A) (s : @F A _ α), (@pt A _ α s).val = f ∧ @W A _ α s
  have detect (A : Type u) [CommRing A] [α : Algebra R A] (s : F A) :
      Q A (pt A s).val ↔ W A s := by
    refine ⟨?_, fun h => ⟨α, s, rfl, h⟩⟩
    rintro ⟨β, t, h, ht⟩
    have eq : β = α := by
      have d := (@pt A _ β t).property.symm.trans
        ((congrArg (fun u : Spec (.of A) ⟶ X => u ≫ p) h).trans (@pt A _ α s).property)
      apply Algebra.algebra_ext
      intro r
      exact congrArg (fun k : CommRingCat.of R ⟶ CommRingCat.of A => k.hom r)
        (Spec.map_injective d)
    subst β
    exact (pt A).injective (Subtype.ext h) ▸ ht
  have equations (A : Type u) [CommRing A] (f : Spec (.of A) ⟶ X) :
      ∃ J : Ideal A, ∀ (B : Type u) [CommRing B] (φ : A →+* B),
        Q B (Spec.map (CommRingCat.ofHom φ) ≫ f) ↔ J.map φ = ⊥ := by
    let α : Algebra R A := (Spec.preimage (f ≫ p)).hom.toAlgebra
    have over : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
      (Spec.map_preimage _).symm
    obtain ⟨s, hs⟩ := (pt A).surjective ⟨f, over⟩
    obtain ⟨J, test⟩ := closed A s
    refine ⟨J, fun B _ φ => ?_⟩
    let β : Algebra R B := (φ.comp (algebraMap R A)).toAlgebra
    let ψ : A →ₐ[R] B := { toRingHom := φ, commutes' := fun _ => rfl }
    have point : (pt B (Fmap A B ψ s)).val = Spec.map (CommRingCat.ofHom φ) ≫ f := by
      exact (pt_natural A B ψ s).trans
        (congrArg (fun u => Spec.map (CommRingCat.ofHom φ) ≫ u) (congrArg Subtype.val hs))
    rw [← point, detect, Ideal.map_eq_bot_iff_le_ker]
    exact test B ψ
  obtain ⟨Z, i, immersion, factor⟩ := exists_closed_of_affine_tests X Q equations
  have restricted (A : Type u) [CommRing A] [Algebra R A] :=
    points_of_factorization (i := i) (p := p) (b := Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (pt A) (W A) (fun s => (factor A _).trans (detect A s))
  choose ptZ comm using restricted
  exact ⟨Z, i, ptZ, immersion, comm⟩

end AlgebraicGeometry.Scheme
