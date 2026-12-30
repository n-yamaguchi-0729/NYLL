/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSections
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPullback
/-!
# Enlarging a family of sections by a curve automorphism

The second family consists of the translated marked section followed by
the translates of the original family. Base change of the automorphism
is an isomorphism on every fibre. Its surjectivity supplies the point to
which the component hypothesis applies.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AlgebraicGeometry.SmoothProperCurve TensorProduct

namespace AlgebraicGeometry.RelPicard

private theorem fibreOfSection {R k : Type} [CommRing R] [Field k] {C : Scheme.{0}}
    {p : C ⟶ Spec (.of R)} (a : SchemeHomOver (𝟙 _) p) (s : Spec (.of k) ⟶ Spec (.of R))
    (y : ↥(pullback p s : Scheme.{0})) (h : (pullback.fst p s).base y ∈ Set.range a.val.base) :
    y = (sectionFibrePoint a s).val.base (IsLocalRing.closedPoint k) := by
  let j := curveChange a.val a.property s
  have inside : y ∈ Set.range j.base := by
    unfold j curveChange
    rw [Scheme.Pullback.range_map]
    exact ⟨h, ⟨(pullback.snd p s).base y, rfl⟩⟩
  obtain ⟨t, rfl⟩ := inside
  let q := pullback.snd (𝟙 (Spec (.of R))) s
  have eq : j = q ≫ (sectionFibrePoint a s).val := by
    apply pullback.hom_ext
    · rw [Category.assoc, show (sectionFibrePoint a s).val ≫ pullback.fst p s = s ≫ a.val from
        pullback.lift_fst _ _ _, ← Category.assoc, curveChange_to_curve]
      have base : pullback.fst (𝟙 (Spec (.of R))) s = q ≫ s :=
        (Category.comp_id _).symm.trans pullback.condition
      rw [base]
    · rw [Category.assoc, (sectionFibrePoint a s).property, Category.comp_id, curveChange_snd]
  rw [eq, Scheme.Hom.comp_apply, Subsingleton.elim (q.base t) (IsLocalRing.closedPoint k)]

private theorem addDisjoint {X : Type} {m : ℕ} (V : Fin (m + 1) → Set X)
    (first : ∀ i : Fin m, Disjoint (V i.succ) (V 0))
    (rest : Pairwise fun i j : Fin m => Disjoint (V i.succ) (V j.succ)) :
    Pairwise fun i j => Disjoint (V i) (V j) :=
  pairwise_fin_succ_iff.mpr ⟨first, fun i => (first i).symm, rest⟩

theorem exists_twoSidedPool_of_oneSided_of_iso
    (R : Type) [CommRing R] {C : Scheme.{0}} (c : C ⟶ Spec (CommRingCat.of R)) (U : C.Opens)
    (ε ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (σ : C ≅ C) (hσ : σ.hom ≫ c = c)
    (hσε : ε.val ≫ σ.hom = ε'.val) (hσU : σ.hom ⁻¹ᵁ U = U)
    [IsSeparated c] (hε'U : Set.range ε'.val.base ⊆ (U : Set C))
    (A₀ B₀ n₀ : ℕ) (f : R)
    (hfar : ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of (Localization.Away f))),
      ¬ Smooth (pullback.snd (baseChange R c (Localization.Away f)) s) →
      let t := specMap R (Localization.Away f)
      let V : Set ↥(pullback (pullback.snd c t) s) :=
        (pullback.fst (pullback.snd c t) s ≫ pullback.fst c t) ⁻¹ᵁ U
      let D := connectedComponentIn V
        ((sectionFibrePoint (sectionBaseChange (Localization.Away f) ε) s).val.base
          (IsLocalRing.closedPoint k))
      let w := curveChange σ.hom hσ t
      (∀ y ∈ D, (curveChange w (curveChange_snd σ.hom hσ t) s).base y ∈ V \ D) ∧
        (sectionFibrePoint (sectionBaseChange (Localization.Away f) ε') s).val.base
          (IsLocalRing.closedPoint k) ∈ V \ D)
    (b M : ℕ) (hM : A₀ * b ^ n₀ + B₀ < M)
    (R' : Type) [CommRing R'] [Algebra R R'] [Algebra (Localization.Away f) R'] [IsScalarTower R
      (Localization.Away f) R']
    [Module.Finite (Localization.Away f) R'] [Algebra.Etale (Localization.Away f) R']
      [Module.FaithfullyFlat (Localization.Away f) R']
    (B : Fin M → Type) [∀ i, CommRing (B i)] [∀ i, Algebra (Localization.Away f) (B i)]
    [∀ i, Module.Finite (Localization.Away f) (B i)] [∀ i, Algebra.Etale (Localization.Away f) (B
      i)]
    (deg : Fin M → ℕ) (hdeg : ∀ i, 1 ≤ deg i) (hdegb : ∀ i, deg i ≤ b)
    (φ : ∀ i, TensorProduct (Localization.Away f) R' (B i) ≃ₐ[R'] (Fin (deg i) → R'))
    (z : ∀ i, Spec (CommRingCat.of (B i)) ⟶ pullback c (specMap R (Localization.Away f)))
    [∀ i, IsClosedImmersion (z i)]
    (hz₁ : ∀ i, z i ≫ baseChange R c (Localization.Away f) = specMap (Localization.Away f) (B i))
    (hz₂ : ∀ i, Set.range (z i).base ⊆
      ((pullback.fst c (specMap R (Localization.Away f)) ⁻¹ᵁ U : (pullback c (specMap R
        (Localization.Away f))).Opens) :
        Set ↥(pullback c (specMap R (Localization.Away f)))))
    (hz₃ : Pairwise fun i j => Disjoint (Set.range (z i).base) (Set.range (z j).base))
    (hz₄ : ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of (Localization.Away f)))
      (i : Fin M),
      (pullback.fst (baseChange R c (Localization.Away f)) s).base ⁻¹' Set.range (z i).base ⊆
        connectedComponentIn
          (((pullback.fst (baseChange R c (Localization.Away f)) s ≫ pullback.fst c (specMap R
            (Localization.Away f))) ⁻¹ᵁ U :
              (pullback (baseChange R c (Localization.Away f)) s).Opens) : Set ↥(pullback
                (baseChange R c (Localization.Away f)) s))
          (((sectionFibrePoint (sectionBaseChange (Localization.Away f) ε) s).val).base
            (IsLocalRing.closedPoint k)))
    (hzinf : ∀ i, Disjoint (Set.range (z i).base) (Set.range (sectionBaseChange (Localization.Away
      f) ε).val.base))
    (hzzero : ∀ i, Disjoint (Set.range (z i).base) (Set.range (sectionBaseChange (Localization.Away
      f) ε').val.base))
    (hzw : ∀ i j, Disjoint (Set.range (z i).base)
      (Set.range (z j ≫ curveChange σ.hom hσ (specMap R (Localization.Away f))).base)) :
    ∃ (b M M' : ℕ)
      (_ : A₀ * b ^ n₀ + B₀ < M) (_ : A₀ * b ^ n₀ + B₀ < M')
      (R' : Type) (_ : CommRing R') (_ : Algebra R R')
      (_ : Algebra (Localization.Away f) R') (_ : IsScalarTower R (Localization.Away f) R')
      (_ : Module.Finite (Localization.Away f) R') (_ : Algebra.Etale (Localization.Away f) R')
      (_ : Module.FaithfullyFlat (Localization.Away f) R')
      (B : Fin M → Type) (_ : ∀ i, CommRing (B i)) (_ : ∀ i, Algebra (Localization.Away f) (B i))
      (_ : ∀ i, Module.Finite (Localization.Away f) (B i)) (_ : ∀ i, Algebra.Etale
        (Localization.Away f) (B i))
      (deg : Fin M → ℕ) (_ : ∀ i, 1 ≤ deg i) (_ : ∀ i, deg i ≤ b)
      (_ : ∀ i, TensorProduct (Localization.Away f) R' (B i) ≃ₐ[R'] (Fin (deg i) → R'))
      (z : ∀ i, Spec (CommRingCat.of (B i)) ⟶ pullback c (specMap R (Localization.Away f)))
      (_ : ∀ i, IsClosedImmersion (z i))
      (B' : Fin M' → Type) (_ : ∀ i, CommRing (B' i)) (_ : ∀ i, Algebra (Localization.Away f) (B'
        i))
      (_ : ∀ i, Module.Finite (Localization.Away f) (B' i)) (_ : ∀ i, Algebra.Etale
        (Localization.Away f) (B' i))
      (deg' : Fin M' → ℕ) (_ : ∀ i, 1 ≤ deg' i) (_ : ∀ i, deg' i ≤ b)
      (_ : ∀ i, TensorProduct (Localization.Away f) R' (B' i) ≃ₐ[R'] (Fin (deg' i) → R'))
      (z' : ∀ i, Spec (CommRingCat.of (B' i)) ⟶ pullback c (specMap R (Localization.Away f)))
      (_ : ∀ i, IsClosedImmersion (z' i)),
      (∀ i, z i ≫ baseChange R c (Localization.Away f) = specMap (Localization.Away f) (B i)) ∧
      (∀ i, Set.range (z i).base ⊆
        ((pullback.fst c (specMap R (Localization.Away f)) ⁻¹ᵁ U : (pullback c (specMap R
          (Localization.Away f))).Opens) :
          Set ↥(pullback c (specMap R (Localization.Away f))))) ∧
      (Pairwise fun i j => Disjoint (Set.range (z i).base) (Set.range (z j).base)) ∧
      (∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of
        (Localization.Away f)))
        (i : Fin M),
        (pullback.fst (baseChange R c (Localization.Away f)) s).base ⁻¹' Set.range (z i).base ⊆
          connectedComponentIn
            (((pullback.fst (baseChange R c (Localization.Away f)) s ≫ pullback.fst c (specMap R
              (Localization.Away f))) ⁻¹ᵁ U :
                (pullback (baseChange R c (Localization.Away f)) s).Opens) : Set ↥(pullback
                  (baseChange R c (Localization.Away f)) s))
            (((sectionFibrePoint (sectionBaseChange (Localization.Away f) ε) s).val).base
              (IsLocalRing.closedPoint k))) ∧
      (∃ j, deg' j ≤ 1) ∧
      (∀ i, z' i ≫ baseChange R c (Localization.Away f) = specMap (Localization.Away f) (B' i)) ∧
      (∀ i, Set.range (z' i).base ⊆
        ((pullback.fst c (specMap R (Localization.Away f)) ⁻¹ᵁ U : (pullback c (specMap R
          (Localization.Away f))).Opens) :
          Set ↥(pullback c (specMap R (Localization.Away f))))) ∧
      (Pairwise fun i j => Disjoint (Set.range (z' i).base) (Set.range (z' j).base)) ∧
      (∀ i j, Disjoint (Set.range (z i).base) (Set.range (z' j).base)) ∧
      (∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of
        (Localization.Away f)))
        (i : Fin M'), ¬ Smooth (pullback.snd (baseChange R c (Localization.Away f)) s) →
        (pullback.fst (baseChange R c (Localization.Away f)) s).base ⁻¹' Set.range (z' i).base ⊆
          (((pullback.fst (baseChange R c (Localization.Away f)) s ≫ pullback.fst c (specMap R
            (Localization.Away f))) ⁻¹ᵁ U :
                (pullback (baseChange R c (Localization.Away f)) s).Opens) : Set ↥(pullback
                  (baseChange R c (Localization.Away f)) s)) \
          connectedComponentIn
            (((pullback.fst (baseChange R c (Localization.Away f)) s ≫ pullback.fst c (specMap R
              (Localization.Away f))) ⁻¹ᵁ U :
                (pullback (baseChange R c (Localization.Away f)) s).Opens) : Set ↥(pullback
                  (baseChange R c (Localization.Away f)) s))
            (((sectionFibrePoint (sectionBaseChange (Localization.Away f) ε) s).val).base
              (IsLocalRing.closedPoint k))) := by
  let A := Localization.Away f
  let t := specMap R A
  let p := baseChange R c A
  let w := curveChange σ.hom hσ t
  have : IsIso w := by unfold w curveChange; infer_instance
  have over : w ≫ p = p := curveChange_snd _ _ _
  let a := sectionBaseChange A ε
  let d := sectionBaseChange A ε'
  have moved : a.val ≫ w = d.val :=
    rigSection_curveChange (ε := ε') (ε' := ε) σ.hom hσ hσε t
  have : IsClosedImmersion d.val := by
    have : IsClosedImmersion (d.val ≫ p) := by rw [d.property]; infer_instance
    exact IsClosedImmersion.of_comp d.val p
  let rings : Fin (M + 1) → Type := Fin.cases A B
  let cr : ∀ i, CommRing (rings i) := Fin.cases (inferInstance : (CommRing A))
    (fun i => (inferInstance : (CommRing (B i))))
  let alg : ∀ i, Algebra A (rings i) := Fin.cases (inferInstance : (Algebra A A))
    (fun i => (inferInstance : (Algebra A (B i))))
  let degrees : Fin (M + 1) → ℕ := Fin.cases 1 deg
  let sections : ∀ i, Spec (.of (rings i)) ⟶ pullback c t :=
    Fin.cases d.val (fun i => z i ≫ w)
  have bound : 1 ≤ b := by
    let i : Fin M := ⟨0, (Nat.zero_le _).trans_lt hM⟩
    exact (hdeg i).trans (hdegb i)
  have image {Y : Scheme.{0}} (g : Y ⟶ pullback c t) :
      Set.range (g ≫ w).base = w.base '' Set.range g.base := Set.range_comp w.base g.base
  have injective : Function.Injective w.base := (Scheme.homeoOfIso (asIso w)).injective
  refine ⟨b, M, M + 1, hM, Nat.lt_succ_of_lt hM, R', inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    B, inferInstance, inferInstance, inferInstance, inferInstance, deg, hdeg, hdegb,
    φ, z, inferInstance, rings, cr, alg, ?_, ?_, degrees, Fin.cases le_rfl hdeg,
    Fin.cases bound hdegb, ?_, sections, ?_, hz₁, hz₂, hz₃, hz₄, ⟨0, le_rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.cases (inferInstance : (Module.Finite A A))
      (fun i => (inferInstance : (Module.Finite A (B i))))
  · exact Fin.cases (inferInstance : (Algebra.Etale A A))
      (fun i => (inferInstance : (Algebra.Etale A (B i))))
  · exact Fin.cases ((Algebra.TensorProduct.rid A R' R').trans
      (AlgEquiv.funUnique R' (Fin 1) R').symm) φ
  · exact Fin.cases (inferInstance : (IsClosedImmersion d.val))
      (fun i => (inferInstance : (IsClosedImmersion (z i ≫ w))))
  · refine Fin.cases ?_ (fun i => ?_)
    · change d.val ≫ p = Spec.map (CommRingCat.ofHom (RingHom.id A))
      rw [d.property, CommRingCat.ofHom_id, Spec.map_id]
    · exact (Category.assoc (z i) w p).trans ((congrArg (z i ≫ ·) over).trans (hz₁ i))
  · refine Fin.cases ?_ (fun i => ?_)
    · refine Set.range_subset_iff.mpr fun x => ?_
      change (d.val ≫ pullback.fst c t).base x ∈ U
      rw [sectionBaseChange_coe_fst]
      exact hε'U ⟨t.base x, rfl⟩
    · refine Set.range_subset_iff.mpr fun x => ?_
      change ((z i ≫ w) ≫ pullback.fst c t).base x ∈ U
      rw [Category.assoc, curveChange_to_curve, ← Category.assoc]
      change (z i ≫ pullback.fst c t).base x ∈ σ.hom ⁻¹ᵁ U
      rw [hσU]
      exact hz₂ i ⟨x, rfl⟩
  · apply addDisjoint (fun i => Set.range (sections i).base)
    · intro i
      change Disjoint (Set.range (z i ≫ w).base) (Set.range d.val.base)
      rw [← moved, image, image]
      exact (Set.disjoint_image_iff injective).mpr (hzinf i)
    · intro i j ne
      change Disjoint (Set.range (z i ≫ w).base) (Set.range (z j ≫ w).base)
      rw [image, image]
      exact (Set.disjoint_image_iff injective).mpr (hz₃ ne)
  · exact fun i => Fin.cases (hzzero i) (hzw i)
  · intro k _ _ s i singular
    obtain ⟨transport, marked⟩ := hfar k s singular
    induction i using Fin.cases with
    | zero =>
      intro y hy
      rw [fibreOfSection d s y hy]
      exact marked
    | succ j =>
      let u := curveChange w over s
      have : IsIso u := by unfold u curveChange; infer_instance
      intro y hy
      obtain ⟨x, rfl⟩ := (Scheme.homeoOfIso (asIso u)).surjective y
      apply transport x
      change (u ≫ pullback.fst p s).base x ∈ Set.range (z j ≫ w).base at hy
      rw [curveChange_to_curve, image] at hy
      exact hz₄ k s j ((injective.mem_set_image (a := (pullback.fst p s).base x)).mp hy)

end AlgebraicGeometry.RelPicard
