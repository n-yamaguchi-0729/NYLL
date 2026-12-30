/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.LineBundles.InvertibleComapSectionIdealPowComapI
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import all Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! # Length of a finite scheme on a component containing its support -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra AlgebraicCurve

namespace AlgebraicGeometry.RelPicard

namespace Component

variable {X Y S : Scheme.{u}}

private theorem rankPostcomp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (hg : Function.Bijective g) :
    (g.comp f).finrank = f.finrank := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  let e : B →ₐ[A] C := { g with commutes' := fun _ => rfl }
  exact Module.rankAtStalk_eq_of_equiv (AlgEquiv.ofBijective e hg).symm.toLinearEquiv

private theorem rankIso (e : Y ≅ X) (p : X ⟶ S) :
    (e.hom ≫ p).finrank = p.finrank := by
  funext s
  let a := S.affineOpenCover.f (S.affineOpenCover.idx s)
  let b : pullback (e.hom ≫ p) a ≅ pullback p a :=
    (pullbackRightPullbackFstIso p a e.hom).symm ≪≫ asIso (pullback.snd e.hom (pullback.fst p a))
  have eq : b.hom ≫ pullback.snd p a = pullback.snd (e.hom ≫ p) a :=
    (Category.assoc _ _ _).trans (pullbackRightPullbackFstIso_inv_snd_snd p a e.hom)
  change (pullback.snd (e.hom ≫ p) a).appTop.hom.finrank _ =
    (pullback.snd p a).appTop.hom.finrank _
  rw [← eq, Scheme.Hom.comp_appTop]
  have iso : IsIso b.hom.appTop := by
    change IsIso (Scheme.Γ.map b.hom.op)
    infer_instance
  exact congrFun (rankPostcomp (pullback.snd p a).appTop.hom b.hom.appTop.hom
    (ConcreteCategory.bijective_of_isIso b.hom.appTop)) _

/-- The subscheme is finite with constant fibre rank over the base. -/
@[expose] def Length (p : X ⟶ S) (I : X.IdealSheafData) (n : ℕ) : Prop :=
  IsFinite (I.subschemeι ≫ p) ∧ ∀ s, (I.subschemeι ≫ p).finrank s = n

theorem lengthOnOpen (j : Y ⟶ X) [IsOpenImmersion j] (p : X ⟶ S)
    (I : X.IdealSheafData) (h : (I.support : Set X) ⊆ Set.range j) (n : ℕ) :
    Length (j ≫ p) (I.comap j) n ↔ Length p I n := by
  obtain ⟨e, over⟩ := Scheme.IdealSheafData.exists_iso_subscheme_comap_of_support_subset_range I j h
  have eq : (I.comap j).subschemeι ≫ j ≫ p = e.hom ≫ (I.subschemeι ≫ p) := by
    rw [← Category.assoc, ← over, Category.assoc]
  unfold Length
  rw [eq]
  rw [rankIso]
  constructor
  · rintro ⟨fin, deg⟩
    refine ⟨?_, deg⟩
    · have := (inferInstance : IsFinite (e.inv ≫ e.hom ≫ I.subschemeι ≫ p))
      rwa [Iso.inv_hom_id_assoc] at this
  · rintro ⟨fin, deg⟩
    exact ⟨inferInstance, deg⟩

theorem lengthOnComponent (i : Y ⟶ X) (W : X.Opens) [IsOpenImmersion ((i ⁻¹ᵁ W).ι ≫ i)]
    (covers : (W : Set X) ⊆ Set.range i) {p : X ⟶ S} {q : Y ⟶ S} (over : i ≫ p = q)
    {I : X.IdealSheafData} (inside : (I.support : Set X) ⊆ (W : Set X))
    {n : ℕ} (len : Length p I n) : Length q (I.comap i) n := by
  have covered : (I.support : Set X) ⊆ Set.range ((i ⁻¹ᵁ W).ι ≫ i) := by
    intro z hz
    obtain ⟨a, rfl⟩ := covers (inside hz)
    exact ⟨⟨a, inside hz⟩, rfl⟩
  have test := (lengthOnOpen ((i ⁻¹ᵁ W).ι ≫ i) p I covered n).mpr len
  rw [Scheme.IdealSheafData.comap_comp, Category.assoc, over] at test
  exact (lengthOnOpen (i ⁻¹ᵁ W).ι q (I.comap i) (preimageSupport i inside) n).mp test

theorem fibreLength {R : Type u} [CommRing R] {C T : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} [IsSeparated c] {t : T ⟶ Spec (.of R)} {e : ℕ}
      (D : RelEffCartierDiv c e t)
    {k : Type u} [Field k] (pt : Spec (.of k) ⟶ T)
    (i : Y ⟶ pullback (pullback.snd c t) pt) {q : Y ⟶ Spec (.of k)}
    (over : i ≫ fibreAt c t pt = q) (W : (pullback (pullback.snd c t) pt).Opens)
    [IsOpenImmersion ((i ⁻¹ᵁ W).ι ≫ i)] (covers : (W : Set _) ⊆ Set.range i)
    (h : ∀ z, pullback.fst (pullback.snd c t) pt z ∈ D.I.support → z ∈ W) :
    Length q (D.I.comap (i ≫ pullback.fst (pullback.snd c t) pt)) e := by
  rw [Scheme.IdealSheafData.comap_comp]
  refine lengthOnComponent i W covers over ?_ ?_
  · rw [Scheme.IdealSheafData.support_comap]
    intro z hz
    exact h z hz
  · let φ := fibreIso c t pt (pt ≫ t) rfl
    let E := D.pullbackAlong pt rfl
    have all : (E.I.support : Set _) ⊆ Set.range φ.hom := by
      intro z _
      exact ⟨φ.inv z, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩
    rw [fibreIdeal pt D, ← fibreIso_hom_snd c t pt (pt ≫ t) rfl]
    exact (lengthOnOpen φ.hom _ E.I all e).mpr ⟨E.isFinite, E.finrank_eq⟩

end Component

theorem isFinite_and_finrank_subscheme_comap_sectionIdeal_pow_and_comap_I
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (hεU : Set.range ε.val ⊆ (U : Set C))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (r : ℕ) {e : ℕ} (D : RelEffCartierDiv c e t)
    {k : Type u} [Field k] (pt : Spec (CommRingCat.of k) ⟶ T)
    {F₁ : Type u} [Field F₁] [Algebra k F₁] (M₁ : CurveModel k F₁)
    (i₁ : M₁.C ⟶ pullback (pullback.snd c t) pt) (hi₁ : i₁ ≫ fibreAt c t pt = M₁.toBase)
    (W₁ : (pullback (pullback.snd c t) pt).Opens) [IsOpenImmersion ((i₁ ⁻¹ᵁ W₁).ι ≫ i₁)]
    (hW₁ : (W₁ : Set ↥(pullback (pullback.snd c t) pt)) ⊆ Set.range i₁.base)
    (hD : ∀ y : ↥(pullback (pullback.snd c t) pt), (pullback.fst (pullback.snd c t) pt).base y ∈
      D.I.support → y ∈ W₁)
    (hε : ∀ y : ↥(pullback (pullback.snd c t) pt), (pullback.fst (pullback.snd c t) pt).base y ∈
      Set.range (rigSection c t ε).base → y ∈ W₁) :
    IsFinite ((((sectionIdeal c ε t) ^ r).comap (i₁ ≫ pullback.fst (pullback.snd c t)
      pt)).subschemeι ≫ M₁.toBase) ∧
      (∀ q : Spec (CommRingCat.of k),
        ((((sectionIdeal c ε t) ^ r).comap (i₁ ≫ pullback.fst (pullback.snd c t) pt)).subschemeι ≫
          M₁.toBase).finrank q = r) ∧
      IsFinite (((D.I.comap (i₁ ≫ pullback.fst (pullback.snd c t) pt))).subschemeι ≫ M₁.toBase) ∧
      (∀ q : Spec (CommRingCat.of k),
        (((D.I.comap (i₁ ≫ pullback.fst (pullback.snd c t) pt))).subschemeι ≫ M₁.toBase).finrank q
          = e) := by
  obtain ⟨P, eq, _, hs⟩ := Component.marked U ε hεU t r
  rw [← eq]
  have pos := Component.fibreLength P pt i₁ hi₁ W₁ hW₁ fun y hy => hε y (hs hy)
  exact ⟨pos.1, pos.2, Component.fibreLength D pt i₁ hi₁ W₁ hW₁ hD⟩

end AlgebraicGeometry.RelPicard
