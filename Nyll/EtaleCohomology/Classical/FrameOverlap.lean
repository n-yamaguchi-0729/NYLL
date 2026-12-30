/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FramePullback
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.Invertible.Invertible

/-!
# Transition functions for pulled frames

The overlap of two inverse images of frame charts is the inverse image
of their overlap. A regular transition function on the original overlap
therefore gives a lift of both differences appearing in the comparison
of boundary maps.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open Scheme.Modules EtaleCohomology.Classical

namespace EtaleCohomology

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) {M : X.Modules} (hM : IsInvertible M)

omit [IsIntegral X] [IsIntegral Y] in
private theorem transition_pullback {U V W : X.Opens} (i : W ≤ U) (j : W ≤ V)
    (s : Γ(M, U)) (t : Γ(M, V)) (a : (Γ(X, W) : Type u)ˣ)
    (ha : a.val • M.presheaf.map (homOfLE j).op t = M.presheaf.map (homOfLE i).op s) :
    (Units.map (f.app W).hom.toMonoidHom a).val •
      ((Scheme.Modules.pullback f).obj M).presheaf.map
        (homOfLE (show f ⁻¹ᵁ W ≤ f ⁻¹ᵁ V from fun _ hx => j hx)).op
          (pullbackLocalSection f t) =
      ((Scheme.Modules.pullback f).obj M).presheaf.map
        (homOfLE (show f ⁻¹ᵁ W ≤ f ⁻¹ᵁ U from fun _ hx => i hx)).op
          (pullbackLocalSection f s) := by
  rw [map_homOfLE_pullbackLocalSection f j, map_homOfLE_pullbackLocalSection f i]
  exact (pullbackLocalSection_smul f a.val _).symm.trans
    (congrArg (pullbackLocalSection f) ha)

/-- On each overlap the two differences of lifts come from one regular unit
in the inverse-image sheaf, including for a non-dominant morphism. -/
theorem invertibleFrameLift_overlap {U V : X.Opens} [Nonempty U] [Nonempty V]
    [Nonempty (f ⁻¹ᵁ U)] [Nonempty (f ⁻¹ᵁ V)]
    (s : Γ(M, U)) (t : Γ(M, V)) (hs : IsFrameOn s U) (ht : IsFrameOn t V) :
    let S := (etaleGenericUnitShortComplex X).map (etaleAbelianPullback f)
    let T := etaleGenericUnitShortComplex Y
    let P := pullbackOpenSection f (etaleGenericUnitShortComplex X).X₂
    ∃ z : openSections S.X₁ ((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)),
      onOpen S.f _ z =
        restrictOpen S.X₂ inf_le_left (P U (invertibleFrameLift hM U s hs)) -
        restrictOpen S.X₂ inf_le_right (P V (invertibleFrameLift hM V t ht)) ∧
      onOpen T.f _ (onOpen (etaleMultiplicativeGroupPullback f) _ z) =
        restrictOpen T.X₂ inf_le_left (invertibleFrameLift (hM.pullback f) (f ⁻¹ᵁ U)
          (pullbackLocalSection f s) (hs.pullbackLocalSection f)) -
        restrictOpen T.X₂ inf_le_right (invertibleFrameLift (hM.pullback f) (f ⁻¹ᵁ V)
          (pullbackLocalSection f t) (ht.pullbackLocalSection f)) := by
  intro S T P
  obtain ⟨x⟩ := (inferInstance : Nonempty (f ⁻¹ᵁ U))
  obtain ⟨y⟩ := (inferInstance : Nonempty (f ⁻¹ᵁ V))
  obtain ⟨w, hw⟩ := nonempty_preirreducible_inter (f ⁻¹ᵁ U).isOpen (f ⁻¹ᵁ V).isOpen
    ⟨x.val, x.property⟩ ⟨y.val, y.property⟩
  let W := U ⊓ V
  have : Nonempty W := ⟨⟨f w, hw⟩⟩
  have : Nonempty (f ⁻¹ᵁ W) := ⟨⟨w, hw⟩⟩
  let i : W ≤ U := inf_le_left
  let j : W ≤ V := inf_le_right
  obtain ⟨a, ha⟩ := frameSection_unit_smul ((ht.map (homOfLE j)).mono j)
    ((hs.map (homOfLE i)).mono i)
  refine ⟨pullbackOpenSection f (etaleMultiplicativeGroupSheaf X) W (regularOpenUnit W a), ?_, ?_⟩
  · refine (pullbackOpenSection_map f (etaleGenericUnitShortComplex X).f W
      (regularOpenUnit W a)).trans ?_
    refine (congrArg (P W) (invertibleFrameLift_sub hM W _ _
      ((hs.map (homOfLE i)).mono i) ((ht.map (homOfLE j)).mono j) a ha)).trans ?_
    rw [map_sub]
    exact congrArg₂ (· - ·)
      (((pullbackOpenSection_restrict f (etaleGenericUnitShortComplex X).X₂ i
        (invertibleFrameLift hM U s hs)).trans
        (congrArg (P W) (invertibleFrameLift_restrict hM i s hs))).symm)
      (((pullbackOpenSection_restrict f (etaleGenericUnitShortComplex X).X₂ j
        (invertibleFrameLift hM V t ht)).trans
        (congrArg (P W) (invertibleFrameLift_restrict hM j t ht))).symm)
  · refine (congrArg (onOpen T.f (f ⁻¹ᵁ W)) (pullback_regularOpenUnit f W a)).trans ?_
    let i' : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ U := fun _ hx => i hx
    let j' : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ V := fun _ hx => j hx
    refine Eq.trans ?_ (congrArg₂ (· - ·)
      (invertibleFrameLift_restrict (hM.pullback f) i' _ (hs.pullbackLocalSection f))
      (invertibleFrameLift_restrict (hM.pullback f) j' _ (ht.pullbackLocalSection f))).symm
    exact invertibleFrameLift_sub (hM.pullback f) (f ⁻¹ᵁ W) _ _ _ _ _
      (transition_pullback f i j s t a ha)

end EtaleCohomology
