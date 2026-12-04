/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Geometry.Quotients.Action
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndDegree
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFibreSchemeNsmulEqSchemeFibreEndo

/-! # The actual torsor square of a multiplication morphism -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.QuotientEquivalence.SubgroupAction (comp_action')

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (.of R)}
variable (L : RelativeGroupLaw R f) (hc : L.IsCommutative) (n : ℕ)

local notation "e" => Subtype.val (L.one (𝟙 (Spec (CommRingCat.of R))))
local notation "q" => L.schemeNsmul n
local notation "i" => pullback.fst q e
local notation "p₁" => pullback.fst (i ≫ f) f
local notation "p₂" => pullback.snd (i ≫ f) f

private theorem multiplicationKernel_over : i ≫ f = L.schemeKerStr n := by
  calc
    i ≫ f = (i ≫ q) ≫ f := by rw [Category.assoc, L.schemeNsmul_over]
    _ = (L.schemeKerStr n ≫ e) ≫ f := by rw [pullback.condition]
    _ = L.schemeKerStr n := by
      rw [Category.assoc, (L.one (𝟙 (Spec (.of R)))).2, Category.comp_id]

private theorem unit_point {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    (L.one t).1 = t ≫ e := by
  exact (congrArg Subtype.val (L.one_natural _ t t (Category.comp_id t))).symm

private theorem isTorsionPoint_of_comp_kernel {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (z : T ⟶ L.schemeKer n) (hz : z ≫ i ≫ f = t) :
    L.IsTorsionPoint t n ⟨z ≫ i, (Category.assoc _ _ _).trans hz⟩ := by
  apply Subtype.ext
  calc
    (L.nsmul t n ⟨z ≫ i, (Category.assoc _ _ _).trans hz⟩).1 =
        z ≫ i ≫ q := (nsmul_coe_eq_comp_schemeNsmul' L n _).trans (Category.assoc _ _ _)
    _ = z ≫ L.schemeKerStr n ≫ e := congrArg (z ≫ ·) pullback.condition
    _ = t ≫ e := by rw [← Category.assoc, ← L.multiplicationKernel_over n, hz]
    _ = (L.one t).1 := (L.unit_point t).symm

include hc in
private theorem action_preserves_multiplication :
    L.action i ≫ q = p₂ ≫ q := by
  let t := actionSource f i
  let x := L.actionFstPoint i
  let y := L.actionSndPoint i
  have hx : L.IsTorsionPoint t n x :=
    L.isTorsionPoint_of_comp_kernel n t p₁ pullback.condition
  let : CommGroup (SchemeHomOver t f) := L.pointCommGroup hc t
  have H : L.nsmul t n (L.mul t x y) = L.nsmul t n y := by
    change L.nsmul t n (x * y) = L.nsmul t n y
    rw [← L.pointGroup_pow_eq_nsmul t (x * y) n, mul_pow,
      L.pointGroup_pow_eq_nsmul, L.pointGroup_pow_eq_nsmul, hx]
    exact L.one_mul _ _
  exact (nsmul_coe_eq_comp_schemeNsmul' L n (L.mul t x y)).symm.trans
    ((congrArg Subtype.val H).trans (nsmul_coe_eq_comp_schemeNsmul' L n y))

include hc in
/-- The multiplication kernel acts on the actual multiplication map as a
torsor: its action and the second projection give the actual kernel pair. -/
theorem isPullback_action_multiplicationKernel :
    IsPullback (L.action i) p₂ q q := by
  let h := L.action_preserves_multiplication hc n
  let t (S : PullbackCone q q) := S.snd ≫ f
  have ht (S : PullbackCone q q) : S.fst ≫ f = t S := by
    calc
      S.fst ≫ f = (S.fst ≫ q) ≫ f := by rw [Category.assoc, L.schemeNsmul_over]
      _ = (S.snd ≫ q) ≫ f := congrArg (· ≫ f) S.condition
      _ = t S := by rw [Category.assoc, L.schemeNsmul_over]
  let x (S : PullbackCone q q) : SchemeHomOver (t S) f := ⟨S.fst, ht S⟩
  let y (S : PullbackCone q q) : SchemeHomOver (t S) f := ⟨S.snd, rfl⟩
  let z (S : PullbackCone q q) := L.mul (t S) (x S) (L.inv (t S) (y S))
  have hz (S : PullbackCone q q) : (z S).1 ≫ q = t S ≫ e := by
    let : CommGroup (SchemeHomOver (t S) f) := L.pointCommGroup hc (t S)
    have hxy : L.nsmul (t S) n (x S) = L.nsmul (t S) n (y S) := by
      apply Subtype.ext
      rw [nsmul_coe_eq_comp_schemeNsmul', nsmul_coe_eq_comp_schemeNsmul']
      exact S.condition
    have hp : L.nsmul (t S) n (z S) = L.one (t S) := by
      change L.nsmul (t S) n (x S * (y S)⁻¹) = 1
      rw [← L.pointGroup_pow_eq_nsmul (t S) (x S * (y S)⁻¹) n, mul_pow, inv_pow,
        L.pointGroup_pow_eq_nsmul, L.pointGroup_pow_eq_nsmul, hxy]
      exact _root_.mul_inv_cancel _
    exact (nsmul_coe_eq_comp_schemeNsmul' L n (z S)).symm.trans
      ((congrArg Subtype.val hp).trans (L.unit_point (t S)))
  let δ (S : PullbackCone q q) : S.pt ⟶ L.schemeKer n :=
    pullback.lift (z S).1 (t S) (hz S)
  have hδ (S : PullbackCone q q) : δ S ≫ i = (z S).1 := pullback.lift_fst _ _ _
  let l (S : PullbackCone q q) : S.pt ⟶ pullback (i ≫ f) f :=
    pullback.lift (δ S) S.snd
      ((Category.assoc _ _ _).symm.trans (by rw [hδ, (z S).2]))
  have hl₁ (S : PullbackCone q q) : l S ≫ p₁ ≫ i = (z S).1 :=
    (pullback.lift_fst_assoc _ _ _ _).trans (hδ S)
  have hl₂ (S : PullbackCone q q) : l S ≫ p₂ = S.snd := pullback.lift_snd _ _ _
  have act (S : PullbackCone q q) (m : S.pt ⟶ pullback (i ≫ f) f) (hm : m ≫ p₂ = S.snd)
      (a : SchemeHomOver (t S) f) (ha : m ≫ p₁ ≫ i = a.1) :
      m ≫ L.action i = (L.mul (t S) a (y S)).1 := by
    have hbase : m ≫ actionSource f i = t S := by
      change m ≫ p₂ ≫ f = S.snd ≫ f
      rw [← Category.assoc, hm]
    refine (comp_action' L i m (t S) hbase).trans ?_
    exact congrArg Subtype.val
      (congrArg₂ (L.mul (t S)) (Subtype.ext ha) (Subtype.ext hm))
  have hzy (S : PullbackCone q q) : L.mul (t S) (z S) (y S) = x S := by
    change L.mul (t S) (L.mul (t S) (x S) (L.inv (t S) (y S))) (y S) = x S
    rw [L.mul_assoc, L.inv_mul_cancel, L.mul_one]
  refine IsPullback.of_isLimit' ⟨h⟩ (PullbackCone.IsLimit.mk h l ?_ hl₂ ?_)
  · intro S
    exact (act S (l S) (hl₂ S) (z S) (hl₁ S)).trans (congrArg Subtype.val (hzy S))
  · intro S m hm₁ hm₂
    let a : SchemeHomOver (t S) f := ⟨m ≫ p₁ ≫ i, by
      calc
        (m ≫ p₁ ≫ i) ≫ f = m ≫ (p₁ ≫ (i ≫ f)) := by simp only [Category.assoc]
        _ = m ≫ (p₂ ≫ f) := congrArg (m ≫ ·) pullback.condition
        _ = t S := (Category.assoc m p₂ f).symm.trans (congrArg (· ≫ f) hm₂)⟩
    have hxy : L.mul (t S) a (y S) = L.mul (t S) (z S) (y S) := by
      apply Subtype.ext
      rw [hzy]
      exact (act S m hm₂ a rfl).symm.trans hm₁
    let : Group (SchemeHomOver (t S) f) := L.pointGroup (t S)
    have haz : a = z S := mul_right_cancel (show a * y S = z S * y S from hxy)
    have hp : (m ≫ p₁) ≫ i = (l S ≫ p₁) ≫ i := by
      rw [Category.assoc, Category.assoc, hl₁]
      exact congrArg Subtype.val haz
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · exact hp
      · calc
          (m ≫ p₁) ≫ L.schemeKerStr n = ((m ≫ p₁) ≫ i) ≫ f :=
            (congrArg ((m ≫ p₁) ≫ ·) (L.multiplicationKernel_over n).symm).trans
              (Category.assoc _ _ _).symm
          _ = ((l S ≫ p₁) ≫ i) ≫ f := congrArg (· ≫ f) hp
          _ = (l S ≫ p₁) ≫ L.schemeKerStr n :=
            (Category.assoc _ _ _).trans (congrArg ((l S ≫ p₁) ≫ ·)
              (L.multiplicationKernel_over n))
    · exact hm₂.trans (hl₂ S).symm

end GoodReductionJacobian.RelativeGroupLaw
