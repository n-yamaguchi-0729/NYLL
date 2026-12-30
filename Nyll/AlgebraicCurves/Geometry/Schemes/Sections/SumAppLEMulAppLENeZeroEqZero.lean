/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Basic.Complex.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Affine.SeparatedIntersections
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.IsAffineOpenEqAppLEEqAppLEEq
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Equations separating a pair of points from the diagonal

An evaluation on a product of two charts either descends to the
intersection or detects a relation among restricted products. In the
first case the affine coordinate formula identifies the two points.
-/

public section

open CategoryTheory NeronModelInfra
open scoped TensorProduct

namespace AlgebraicGeometry

private theorem product_relation {A B D K : Type} [CommRing A] [CommRing B]
    [CommRing D] [CommRing K] (l : A →+* D) (r : B →+* D) (u : A →+* K) (v : B →+* K)
    (generate : ∀ d : D, ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      d = ∑ j, l (a j) * r (b j))
    (apart : ∀ e : D →+* K, e.comp l = u → e.comp r = v → False) :
    ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      (∑ j, u (a j) * v (b j)) ≠ 0 ∧ (∑ j, l (a j) * r (b j)) = 0 := by
  classical
  let d := Algebra.TensorProduct.lift l.toIntAlgHom r.toIntAlgHom (fun _ _ => Commute.all _ _)
  let p := Algebra.TensorProduct.lift u.toIntAlgHom v.toIntAlgHom (fun _ _ => Commute.all _ _)
  have hd (a : A) (b : B) : d (a ⊗ₜ[ℤ] b) = l a * r b :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hp (a : A) (b : B) : p (a ⊗ₜ[ℤ] b) = u a * v b :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have onto : Function.Surjective d := by
    intro z
    obtain ⟨n, a, b, e⟩ := generate z
    exact ⟨∑ j, a j ⊗ₜ[ℤ] b j, (map_sum d _ _).trans
      ((Finset.sum_congr rfl fun j _ => hd (a j) (b j)).trans e.symm)⟩
  have fails : ¬ RingHom.ker d.toRingHom ≤ RingHom.ker p.toRingHom := by
    intro h
    let e := AlgHom.liftOfSurjective d onto p h
    have eval (a : A) (b : B) : e (l a * r b) = u a * v b := by
      rw [← hd, ← hp]
      exact AlgHom.liftOfSurjective_apply d onto p h _
    apply apart e.toRingHom
    · exact RingHom.ext fun a => by simpa only [map_one, mul_one] using! eval a 1
    · exact RingHom.ext fun b => by simpa only [map_one, one_mul] using! eval 1 b
  have hs : ¬ (RingHom.ker d.toRingHom : Set (A ⊗[ℤ] B)) ⊆
      (RingHom.ker p.toRingHom : Set (A ⊗[ℤ] B)) := fails
  obtain ⟨w, hw, sep⟩ := Set.not_subset.mp hs
  change d w = 0 at hw
  change p w ≠ 0 at sep
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset w
  rw [map_sum, ← Finset.sum_coe_sort] at hw sep
  refine ⟨S.card, fun j => (S.equivFin.symm j).val.1, fun j => (S.equivFin.symm j).val.2,
    ?_, ?_⟩
  · intro zero
    refine sep (Eq.trans ?_ zero)
    apply Fintype.sum_equiv S.equivFin
    intro j
    simp only [Equiv.symm_apply_apply, hp]
  · refine Eq.trans ?_ hw
    apply Fintype.sum_equiv S.equivFin.symm
    intro j
    exact (hd _ _).symm

private theorem chart_point {G : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ G) :
    ∃ U : G.Opens, IsAffineOpen U ∧ ⊤ ≤ p ⁻¹ᵁ U := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of ℂ)))
  obtain ⟨U, aff, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := G) (x := p x) (U := ⊤) trivial
  exact ⟨U, aff, fun y _ => (Subsingleton.elim x y) ▸
    (show x ∈ p ⁻¹ᵁ U from hx)⟩

private theorem coordinate_factor {G : Scheme.{0}} {U W : G.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (sub : W ≤ U)
    (p : Spec (CommRingCat.of ℂ) ⟶ G) (hp : ⊤ ≤ p ⁻¹ᵁ U)
    (e : Γ(G, W) →+* ℂ)
    (eq : e.comp (G.presheaf.map (homOfLE sub).op).hom =
      (p.appLE U ⊤ hp ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom) :
    Spec.map (CommRingCat.ofHom e) ≫ hW.fromSpec = p := by
  have factor : G.presheaf.map (homOfLE sub).op ≫ CommRingCat.ofHom e =
      p.appLE U ⊤ hp ≫ (Scheme.ΓSpecIso (.of ℂ)).hom := CommRingCat.hom_ext eq
  rw [← hU.map_fromSpec hW (homOfLE sub).op, ← Category.assoc, ← Spec.map_comp, factor]
  exact hU.fromSpec_coordinates p hp

theorem exists_sum_appLE_mul_appLE_ne_zero_and_forall_eq_zero_of_ne_of_isSeparated
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} [IsSeparated f]
    (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hxy : x ≠ y) :
    ∃ (U V : G.Opens) (hx : ⊤ ≤ x.val ⁻¹ᵁ U) (hy : ⊤ ≤ y.val ⁻¹ᵁ V) (n : ℕ) (a : Fin n → Γ(G,
      U)) (b :
      Fin n → Γ(G, V)),
      (∑ i : Fin n, (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((x.val.appLE U ⊤ hx) (a i)) *
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((y.val.appLE V ⊤ hy) (b i)) ≠ 0) ∧
      ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hPU : ⊤ ≤ P.val ⁻¹ᵁ U) (hPV : ⊤ ≤ P.val
        ⁻¹ᵁ V),
        ∑ i : Fin n, (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.val.appLE U ⊤ hPU) (a i)) *
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.val.appLE V ⊤ hPV) (b i)) = 0 := by
  obtain ⟨U, u, hx⟩ := chart_point x.val
  obtain ⟨V, v, hy⟩ := chart_point y.val
  obtain ⟨aff, gen⟩ := IsSeparated.isAffineOpen_inf_and_exists_eq_sum_mul_of_isAffineOpen f U V u v
  let l := G.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op
  let r := G.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
  let γ := (Scheme.ΓSpecIso (.of ℂ)).hom
  obtain ⟨n, a, b, sep, relation⟩ := product_relation l.hom r.hom (x.val.appLE U ⊤ hx ≫ γ).hom
    (y.val.appLE V ⊤ hy ≫ γ).hom gen (fun e he he' => hxy (Subtype.ext
      ((coordinate_factor u aff inf_le_left x.val hx e he).symm.trans
        (coordinate_factor v aff inf_le_right y.val hy e he'))))
  refine ⟨U, V, hx, hy, n, a, b, sep, ?_⟩
  intro P hU hV
  have h : ⊤ ≤ P.val ⁻¹ᵁ (U ⊓ V) := fun z hz => ⟨hU hz, hV hz⟩
  let ev := P.val.appLE (U ⊓ V) ⊤ h ≫ γ
  have eval := congrArg ev.hom relation
  rw [map_sum, map_zero] at eval
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) eval
  rw [map_mul]
  change _ = (l ≫ (P.val.appLE (U ⊓ V) ⊤ h ≫ γ)) (a j) *
    (r ≫ (P.val.appLE (U ⊓ V) ⊤ h ≫ γ)) (b j)
  unfold l r
  rw [← Category.assoc, ← Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.map_appLE]
  rfl

end AlgebraicGeometry
