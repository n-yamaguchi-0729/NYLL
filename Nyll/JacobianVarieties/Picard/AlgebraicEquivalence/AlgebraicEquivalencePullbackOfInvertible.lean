/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.FibrewiseAlgebraicEquivalenceOfInvertibleNormCurveChange

/-! # Norms over an open containing a fibre -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra
open AlgebraicGeometry AlgebraicGeometry.RelPicard

namespace JacobianVarieties.Picard.Proofs.RestrictedNormZero.AlgebraicGeometry.RelPicard.CutAuxLoc

export _root_.AlgebraicGeometry.RelPicard.NormChange
  (mapT mapT_snd isFinite_mapT flat_mapT locallyOfFinitePresentation_mapT finrank_mapT
   isPullback_baseChange_mapT nonempty_pullback_fst_ofInvertible_iso)

end JacobianVarieties.Picard.Proofs.RestrictedNormZero.AlgebraicGeometry.RelPicard.CutAuxLoc

namespace AlgebraicGeometry.RelPicard

open NormChange

/-- Factor the top edge of a cartesian square once its bottom edge factors. -/
private theorem throughRestriction {X Y A B : Scheme.{u}} {p : X ⟶ Y} {q : A ⟶ B}
    {i : A ⟶ X} {j : B ⟶ Y} (sq : IsPullback i q p j)
    (V : Y.Opens) (g : B ⟶ (V : Scheme.{u})) (hg : g ≫ V.ι = j) :
    ∃ f : A ⟶ (p ⁻¹ᵁ V : Scheme.{u}), f ≫ (p ⁻¹ᵁ V).ι = i ∧ IsPullback f q (p ∣_ V) g := by
  have box := (isPullback_morphismRestrict p V).flip
  have w : i ≫ p = (q ≫ g) ≫ V.ι := by rw [Category.assoc, hg, sq.w]
  refine ⟨box.lift i (q ≫ g) w, box.lift_fst _ _ _, ?_⟩
  refine IsPullback.of_right ?_ (box.lift_snd _ _ _) box
  rw [IsPullback.lift_fst, hg]
  exact sq

private noncomputable def alongFactor {A B C : Scheme.{u}} {i : A ⟶ B} {j : B ⟶ C}
    {k : A ⟶ C} (h : i ≫ j = k) (L : C.Modules) :
    (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback j).obj L) ≅
      (Scheme.Modules.pullback k).obj L :=
  (Scheme.Modules.pullbackComp i j).app L ≪≫ (Scheme.Modules.pullbackCongr h).app L

theorem IsAlgEquivZero.pullback_ofInvertible_of_iso_normModule_morphismRestrict
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    (π : C' ⟶ C) (hπ : π ≫ c = c') [IsFinite π]
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (L' : (Limits.pullback c' t).Modules) (hL' : Scheme.Modules.IsInvertible L')
    (hfae : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
      IsAlgEquivZero (fibreAt c' t s)
        ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c' t) s)).obj L'))
    (M : (Limits.pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (V : (Limits.pullback c t).Opens) (d : ℕ)
    [Flat (curveChange π hπ t ∣_ V)] [LocallyOfFinitePresentation (curveChange π hπ t ∣_ V)]
    (hd : ∀ y : V, (curveChange π hπ t ∣_ V).finrank y = d)
    (hMV : Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅
      Scheme.Modules.normModule (curveChange π hπ t ∣_ V) d
        ((Scheme.Modules.pullback ((curveChange π hπ t) ⁻¹ᵁ V).ι).obj L')))
    (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T)
    (hs : ∀ x, (Limits.pullback.fst (Limits.pullback.snd c t) s).base x ∈ V) :
    IsAlgEquivZero (fibreAt c t s)
      ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) s)).obj
        (RigidifiedLineBundle.ofInvertible (ε := ε) M hM).L) := by
  let p := curveChange π hπ t
  have : IsFinite p := isFinite_mapT c c' t π hπ
  have D : Degree (p ∣_ V) d := ⟨inferInstance, inferInstance, inferInstance, hd⟩
  let j := pullback.fst (pullback.snd c t) s
  have lands : Set.range j.base ⊆ Set.range V.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact Set.range_subset_iff.mpr hs
  let g := IsOpenImmersion.lift V.ι j lands
  have hg : g ≫ V.ι = j := IsOpenImmersion.lift_fac _ _ _
  have over := curveChange_snd π hπ t
  obtain ⟨f, hf, sq⟩ := throughRestriction (cartesian _ _ s _ over) V g hg
  have trivial := (D.change sq).norm (mapT_snd _ _ s _ over) (hL'.pullback _) (hfae k s)
  obtain ⟨norm⟩ := D.specialize sq (hL'.pullback (p ⁻¹ᵁ V).ι) (alongFactor hf L')
  obtain ⟨rig⟩ := nonempty_pullback_fst_ofInvertible_iso (ε := ε) M hM s
  obtain ⟨localModel⟩ := hMV
  exact trivial.of_iso (norm.symm ≪≫ (Scheme.Modules.pullback g).mapIso localModel.symm ≪≫
    alongFactor hg M ≪≫ rig.symm)

end AlgebraicGeometry.RelPicard
