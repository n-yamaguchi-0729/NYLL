/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.BaseChange.ChartSectionsBaseChange
public import Nyll.JacobianVarieties.Picard.FibreIsoHomCompEq

/-! # Connected components of fibres under inverse image -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

namespace JacobianVarieties.Picard.Proofs.ComponentTransport
namespace AlgebraicGeometry.RelPicard.TZETransport

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
  (A : Type u) [CommRing A] [Algebra R A]

theorem exists_fibreIso_baseChange {k : Type u} [Field k]
    (x' : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) :
    ∃ φ : pullback (baseChange R c A) x' ≅ pullback c (x' ≫ specMap R A),
      φ.hom ≫ pullback.snd c (x' ≫ specMap R A) = pullback.snd (baseChange R c A) x' ∧
      φ.hom ≫ pullback.fst c (x' ≫ specMap R A) =
        pullback.fst (baseChange R c A) x' ≫ pullback.fst c (specMap R A) :=
  ⟨pullbackLeftPullbackSndIso c (specMap R A) x', pullbackLeftPullbackSndIso_hom_snd _ _ _,
    pullbackLeftPullbackSndIso_hom_fst _ _ _⟩

theorem componentAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (V : Set Y) (p q : X) :
    p ∈ connectedComponentIn (e ⁻¹' V) q ↔ e p ∈ connectedComponentIn V (e q) := by
  by_cases h : e q ∈ V
  · have eq := e.symm.image_connectedComponentIn h
    rw [Homeomorph.image_symm, e.symm_apply_apply] at eq
    rw [← eq]
    rfl
  · have hq : q ∉ e ⁻¹' V := h
    rw [connectedComponentIn_eq_empty hq, connectedComponentIn_eq_empty h]
    exact iff_of_false (Set.notMem_empty p) (Set.notMem_empty (e p))

/-- Transport membership in the fibre open and its marked component together. -/
theorem markedFibre (ε : SchemeHomOver (𝟙 _) c) (U : C.Opens)
    {Z ZA : Scheme.{u}} (z : Z ⟶ C) (zA : ZA ⟶ pullback c (specMap R A))
    (hz : Set.range (zA ≫ pullback.fst c (specMap R A)).base ⊆ Set.range z.base)
    {k : Type u} [Field k] (s : Spec (.of k) ⟶ Spec (.of A))
    (p : ↥(pullback (baseChange R c A) s))
    (hp : (pullback.fst (baseChange R c A) s).base p ∈ Set.range zA.base) :
    let t := s ≫ specMap R A
    let V := (pullback.fst c t ⁻¹ᵁ U : (pullback c t).Opens)
    let W := (pullback.fst (baseChange R c A) s ⁻¹ᵁ (pullback.fst c (specMap R A) ⁻¹ᵁ U) :
      (pullback (baseChange R c A) s).Opens)
    ∃ q : ↥(pullback c t), (pullback.fst c t).base q ∈ Set.range z.base ∧
      (p ∈ W ↔ q ∈ V) ∧
      (p ∈ connectedComponentIn (W : Set _) ((sectionFibrePoint (sectionBaseChange A ε) s).val.base
        (IsLocalRing.closedPoint k)) ↔
       q ∈ connectedComponentIn (V : Set _) ((sectionFibrePoint ε t).val.base
        (IsLocalRing.closedPoint k))) := by
  intro t V W
  let i := pullbackLeftPullbackSndIso c (specMap R A) s
  let e := Scheme.homeoOfIso i
  have fst : i.hom ≫ pullback.fst c t =
      pullback.fst (baseChange R c A) s ≫ pullback.fst c (specMap R A) :=
    pullbackLeftPullbackSndIso_hom_fst _ _ _
  have w : W = i.hom ⁻¹ᵁ V := by
    unfold W V
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, fst]
  refine ⟨e p, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hp
    apply hz
    exact ⟨a, (congrArg (pullback.fst c (specMap R A)).base ha).trans
      (congrArg (fun g : pullback (baseChange R c A) s ⟶ C => g.base p) fst.symm)⟩
  · rw [w]
    rfl
  · rw [w, ← sectionFibrePoint_sectionBaseChange_comp c ε s]
    exact componentAt e (V : Set _) p _

end JacobianVarieties.Picard.Proofs.ComponentTransport.AlgebraicGeometry.RelPicard.TZETransport

namespace AlgebraicGeometry.RelPicard

open JacobianVarieties.Picard.Proofs.ComponentTransport.AlgebraicGeometry.RelPicard.TZETransport
  (markedFibre)

theorem preimage_range_subset_connectedComponentIn_fibre_baseChange
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (A : Type u) [CommRing A] [Algebra R A]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (U : C.Opens)
    {Z ZA : Scheme.{u}} (z : Z ⟶ C) (zA : ZA ⟶ pullback c (specMap R A))
    (hzA : Set.range (zA ≫ pullback.fst c (specMap R A)).base ⊆ Set.range z.base)
    (hzε : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      (pullback.fst c s).base ⁻¹' Set.range z.base ⊆
        connectedComponentIn ((pullback.fst c s ⁻¹ᵁ U : (pullback c s).Opens) : Set ↥(pullback c s))
          (((sectionFibrePoint ε s).val).base (IsLocalRing.closedPoint k))) :
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (s' : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)),
      (pullback.fst (baseChange R c A) s').base ⁻¹' Set.range zA.base ⊆
        connectedComponentIn
          ((pullback.fst (baseChange R c A) s' ⁻¹ᵁ (pullback.fst c (specMap R A) ⁻¹ᵁ U) :
              (pullback (baseChange R c A) s').Opens) : Set ↥(pullback (baseChange R c A) s'))
          (((sectionFibrePoint (sectionBaseChange A ε) s').val).base
            (IsLocalRing.closedPoint k)) := by
  intro k _ _ s p hp
  obtain ⟨q, hq, _, component⟩ := markedFibre c A ε U z zA hzA s p hp
  exact component.mpr (hzε k (s ≫ specMap R A) hq)

end AlgebraicGeometry.RelPicard
