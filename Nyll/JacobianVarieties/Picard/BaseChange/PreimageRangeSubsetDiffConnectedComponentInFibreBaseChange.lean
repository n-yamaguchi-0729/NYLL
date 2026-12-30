/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.BaseChange.PreimageRangeSubsetConnectedComponentInFibreBaseChange

/-! # The complement of a marked fibre component after base change -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

namespace JacobianVarieties.Picard.Proofs.ComponentComplement
namespace AlgebraicGeometry.RelPicard.TZETransport

export JacobianVarieties.Picard.Proofs.ComponentTransport.AlgebraicGeometry.RelPicard.TZETransport
  (exists_fibreIso_baseChange)

end JacobianVarieties.Picard.Proofs.ComponentComplement.AlgebraicGeometry.RelPicard.TZETransport

namespace AlgebraicGeometry.RelPicard

open JacobianVarieties.Picard.Proofs.ComponentTransport.AlgebraicGeometry.RelPicard.TZETransport
  (markedFibre)

theorem preimage_range_subset_diff_connectedComponentIn_fibre_baseChange_of_not_smooth
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (A : Type u) [CommRing A] [Algebra R A]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (U : C.Opens)
    {Z ZA : Scheme.{u}} (z : Z ⟶ C) (zA : ZA ⟶ pullback c (specMap R A))
    (hzA : Set.range (zA ≫ pullback.fst c (specMap R A)).base ⊆ Set.range z.base)
    (hz'ε : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      ¬ Smooth (pullback.snd c s) →
      (pullback.fst c s).base ⁻¹' Set.range z.base ⊆
        ((pullback.fst c s ⁻¹ᵁ U : (pullback c s).Opens) : Set ↥(pullback c s)) \
          connectedComponentIn ((pullback.fst c s ⁻¹ᵁ U : (pullback c s).Opens) :
            Set ↥(pullback c s))
            (((sectionFibrePoint ε s).val).base (IsLocalRing.closedPoint k))) :
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (s' : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)),
      ¬ Smooth (pullback.snd (baseChange R c A) s') →
      (pullback.fst (baseChange R c A) s').base ⁻¹' Set.range zA.base ⊆
        ((pullback.fst (baseChange R c A) s' ⁻¹ᵁ (pullback.fst c (specMap R A) ⁻¹ᵁ U) :
            (pullback (baseChange R c A) s').Opens) : Set ↥(pullback (baseChange R c A) s')) \
          connectedComponentIn
            ((pullback.fst (baseChange R c A) s' ⁻¹ᵁ (pullback.fst c (specMap R A) ⁻¹ᵁ U) :
                (pullback (baseChange R c A) s').Opens) : Set ↥(pullback (baseChange R c A) s'))
            (((sectionFibrePoint (sectionBaseChange A ε) s').val).base
              (IsLocalRing.closedPoint k)) := by
  intro k _ _ s singular p hp
  have ns : ¬ Smooth (pullback.snd c (s ≫ specMap R A)) := by
    intro smooth
    apply singular
    rw [← pullbackLeftPullbackSndIso_hom_snd c (specMap R A) s]
    infer_instance
  obtain ⟨q, hq, inside, component⟩ := markedFibre c A ε U z zA hzA s p hp
  have outside := hz'ε k (s ≫ specMap R A) ns hq
  exact ⟨inside.mpr outside.1, fun h => outside.2 (component.mp h)⟩

end AlgebraicGeometry.RelPicard
