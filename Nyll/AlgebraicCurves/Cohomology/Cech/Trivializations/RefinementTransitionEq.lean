/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.IsUnitTransitionTransitionFaceMulEq
public import Mathlib.CategoryTheory.Iso
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.UnitAutSectionTransUnitAutSectionRefl
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackCompHomAppCompPullbackUnitIsoHom
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackUnitIsoConjAppTopOneEqAppTop

public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.ComapTransition

/-! # Transitions under a refinement

Each chosen index gives a frame on the refined open. Their ratio
works for ordered, reversed and repeated pairs alike. Sorting is
only needed to compare the result to the stored degree-one cochain.
-/

@[expose] public noncomputable section

open CategoryTheory
universe u

namespace AlgebraicGeometry.Scheme.Modules.CechTrivialisation

open TrivialisationTransport

variable {X Y : Scheme.{u}} {𝒱 : Y.OrderedAffineCover} {𝒲 : X.OrderedAffineCover}
    (h : X ⟶ Y) (lam : 𝒲.ι → 𝒱.ι) (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒱.U (lam w))
    {M : Y.Modules} (τ : CechTrivialisation 𝒱 M)

/-- The refinement of the cover along the given morphism. -/
def refinement (h : X ⟶ Y) (lam : 𝒲.ι → 𝒱.ι) (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒱.U (lam w))
    (τ : CechTrivialisation 𝒱 M) : CechTrivialisation 𝒲 ((pullback h).obj M) :=
  fun w => chart τ h (lam w) (hlam w)

theorem refinement_restrict (w : 𝒲.ι) {W : X.Opens} (sub : W ≤ 𝒲.U w) :
    (refinement (𝒲 := 𝒲) h lam hlam τ).restrict sub = chart τ h (lam w) (sub.trans (hlam w)) :=
  chart_restrict τ h (lam w) (hlam w) sub

theorem refinement_ratio (s : 𝒲.Idx 1) (U : Y.Opens) (sub : 𝒲.inter s ≤ h ⁻¹ᵁ U)
    (a b : 𝒱.ι) (ha : U ≤ 𝒱.U a) (hb : U ≤ 𝒱.U b)
    (left : a = lam (s.val 0)) (right : b = lam (s.val 1)) :
    (refinement (𝒲 := 𝒲) h lam hlam τ).transition s =
      (X.presheaf.map (homOfLE sub).op).hom ((h.app U).hom (τ.transitionSection U a b ha hb)) := by
  subst a b
  unfold transition transitionSection
  rw [refinement_restrict, refinement_restrict]
  exact ratio_chart τ h sub _ _ ha hb _ _

private theorem ordered_endpoints {I : Type*} [LinearOrder I] {x y a b : I}
    (xy : x < y) (ab : a < b) (left : x = a ∨ x = b) (right : y = a ∨ y = b) :
    x = a ∧ y = b :=
  ⟨left.resolve_right (fun e => xy.not_ge (e.symm ▸ right.elim
    (fun f => f.trans_le ab.le) (fun f => f.le))),
   right.resolve_left (fun e => xy.not_ge (e.symm ▸ left.elim
    (fun f => f.ge) (fun f => ab.le.trans_eq f.symm)))⟩

private theorem endpoints (𝒲 : X.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
    (lam : 𝒲.ι → 𝒱.ι) (s : 𝒲.Idx 1) (inj : Function.Injective (lam ∘ s.val))
    (i : Fin 2) :
    (𝒲.sortIdx 𝒱 lam s inj).val i = lam (s.val 0) ∨ (𝒲.sortIdx 𝒱 lam s inj).val i =
      lam (s.val 1) := by
  rw [𝒲.sortIdx_val]
  have cases : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  exact (cases (Tuple.sort (lam ∘ s.val) i)).imp (congrArg (lam ∘ s.val)) (congrArg (lam ∘ s.val))

private theorem inverse_ratio (U : Y.Opens) (a b : 𝒱.ι) (ha : U ≤ 𝒱.U a) (hb : U ≤ 𝒱.U b) :
    τ.transitionSection U b a hb ha * τ.transitionSection U a b ha hb = 1 :=
  unitAutSection_symm_mul U ((τ.restrict ha).symm ≪≫ τ.restrict hb)

private theorem chart_self {U : X.Opens} (a b : 𝒱.ι)
    (ha : U ≤ h ⁻¹ᵁ 𝒱.U a) (hb : U ≤ h ⁻¹ᵁ 𝒱.U b) (eq : a = b) :
    unitAutSection U ((chart τ h a ha).symm ≪≫ chart τ h b hb) = 1 := by
  subst b
  exact (congrArg (unitAutSection U) (Iso.symm_self_id (chart τ h a ha))).trans
    (unitAutSection_refl U)

theorem exists_refinement_transition_eq
    {X Y : Scheme.{u}} (h : X ⟶ Y) (𝒱 : Y.OrderedAffineCover) (𝒲 : X.OrderedAffineCover) (lam :
      𝒲.ι → 𝒱.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒱.U (lam w))
    (𝓜 : Y.Modules) (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜) :
    ∃ τ' : Scheme.Modules.CechTrivialisation 𝒲 ((Scheme.Modules.pullback h).obj 𝓜),
      (∀ w : 𝒲.ι, τ' w =
        ((Scheme.Modules.pullbackComp (𝒲.U w).ι h).app 𝓜) ≪≫
          ((Scheme.Modules.pullbackCongr
              (show (𝒲.U w).ι ≫ h = (X.homOfLE (hlam w) ≫ (h ∣_ 𝒱.U (lam w))) ≫ (𝒱.U (lam w)).ι by
                rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι])).app
                  𝓜) ≪≫
          ((Scheme.Modules.pullbackComp (X.homOfLE (hlam w) ≫ (h ∣_ 𝒱.U (lam w))) (𝒱.U (lam
            w)).ι).app 𝓜).symm ≪≫
          (Scheme.Modules.pullback (X.homOfLE (hlam w) ≫ (h ∣_ 𝒱.U (lam w)))).mapIso (τ (lam w)) ≪≫
          Scheme.Modules.pullbackUnitIso (X.homOfLE (hlam w) ≫ (h ∣_ 𝒱.U (lam w)))) ∧
      (∀ s : 𝒲.Idx 1, lam (s.val 0) = lam (s.val 1) → τ'.transition s = 1) ∧
      (∀ (s : 𝒲.Idx 1) (hinj : Function.Injective (lam ∘ s.val)), lam (s.val 0) < lam (s.val 1) →
        τ'.transition s =
          (X.presheaf.map (homOfLE (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s hinj)).op).hom
            ((h.app (𝒱.inter (𝒲.sortIdx 𝒱 lam s hinj))).hom (τ.transition (𝒲.sortIdx 𝒱 lam s
              hinj)))) ∧
      (∀ (s : 𝒲.Idx 1) (hinj : Function.Injective (lam ∘ s.val)), lam (s.val 1) < lam (s.val 0) →
        τ'.transition s *
          (X.presheaf.map (homOfLE (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s hinj)).op).hom
            ((h.app (𝒱.inter (𝒲.sortIdx 𝒱 lam s hinj))).hom (τ.transition (𝒲.sortIdx 𝒱 lam s
              hinj))) = 1) := by
  refine ⟨refinement (𝒲 := 𝒲) h lam hlam τ, fun w => ?_, fun s eq => ?_, fun s inj lt => ?_,
    fun s inj gt => ?_⟩
  · have reverse {A : Scheme.{u}} {f g : A ⟶ Y} (e : f = g) :
        ((pullbackCongr e).app 𝓜).symm = (pullbackCongr e.symm).app 𝓜 := by
      cases e
      rfl
    unfold refinement chart restrictTrivialisation
    rw [reverse] ; rfl
  · unfold transition transitionSection
    rw [refinement_restrict, refinement_restrict]
    exact chart_self h τ _ _ _ _ eq
  · let t := 𝒲.sortIdx 𝒱 lam s inj
    obtain ⟨left, right⟩ := ordered_endpoints (t.property (show (0 : Fin 2) < 1 by decide))
      lt (endpoints 𝒲 𝒱 lam s inj 0) (endpoints 𝒲 𝒱 lam s inj 1)
    exact refinement_ratio (𝒲 := 𝒲) h lam hlam τ s _
      (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s inj)
      _ _ (𝒱.inter_le t 0) (𝒱.inter_le t 1) left right
  · let t := 𝒲.sortIdx 𝒱 lam s inj
    obtain ⟨left, right⟩ := ordered_endpoints (t.property (show (0 : Fin 2) < 1 by decide))
      gt (endpoints 𝒲 𝒱 lam s inj 0).symm (endpoints 𝒲 𝒱 lam s inj 1).symm
    rw [refinement_ratio (𝒲 := 𝒲) h lam hlam τ s _
      (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s inj)
      _ _ (𝒱.inter_le t 1) (𝒱.inter_le t 0) right left,
      ← map_mul, ← map_mul, transition_eq_transitionSection, inverse_ratio, map_one, map_one]

end AlgebraicGeometry.Scheme.Modules.CechTrivialisation
