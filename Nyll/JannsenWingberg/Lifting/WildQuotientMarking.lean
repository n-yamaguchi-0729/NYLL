/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.FiniteTwoLayerDescent

/-! # Wild quotient markings in the ambient lower central tower -/

@[expose] public section

namespace JannsenWingberg.LowerQCentral

open scoped commutatorElement

/-- An intrinsic wild quotient is the image of the wild group in the ambient quotient. -/
noncomputable def wildQuotientEquivMap {H : Type*} [Group H]
    (W : Subgroup H) [W.Normal] (Q i : ℕ) :
    W ⧸ term (G := W) Q i ≃* W.map (QuotientGroup.mk' (ambientTerm W Q i)) := by
  let π := QuotientGroup.mk' (ambientTerm W Q i)
  let f := π.comp W.subtype
  have hker : f.ker = term (G := W) Q i := by
    ext x
    change π (x : H) = 1 ↔ x ∈ term (G := W) Q i
    exact (QuotientGroup.eq_one_iff (N := ambientTerm W Q i) _).trans
      (Subgroup.mem_map_iff_mem (f := W.subtype) Subtype.val_injective)
  have hrange : f.range = W.map π := by
    change (π.comp W.subtype).range = _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hrange))

@[simp] theorem wildQuotientEquivMap_mk {H : Type*} [Group H]
    (W : Subgroup H) [W.Normal] (Q i : ℕ) (w : W) :
    (wildQuotientEquivMap W Q i (QuotientGroup.mk' (term (G := W) Q i) w)).val =
      QuotientGroup.mk' (ambientTerm W Q i) (w : H) := rfl

section ImageMarking

variable {G H : Type*} [Group G] [Group H] (P : Subgroup G)
variable (W : Subgroup H) [W.Normal] (Q : ℕ) {i : ℕ}
variable (f : G →* H ⧸ ambientTerm W Q i)
variable (hf : P.map f = W.map (QuotientGroup.mk' (ambientTerm W Q i))) (hi : 1 ≤ i)

/-- A homomorphism carrying `P` onto the wild image marks its first intrinsic quotient. -/
noncomputable def wildQuotientMarking : P →* W ⧸ term (G := W) Q 1 :=
  let e := (MulEquiv.subgroupCongr hf).trans (wildQuotientEquivMap W Q i).symm
  let transition := QuotientGroup.map (term (G := W) Q i) (term (G := W) Q 1)
    (MonoidHom.id W) (term_antitone Q hi)
  transition.comp (e.toMonoidHom.comp (f.subgroupMap P))

/-- The marking obtained from a homomorphism onto the wild image is surjective. -/
theorem wildQuotientMarking_surjective :
    Function.Surjective (wildQuotientMarking P W Q f hf hi) := by
  let e := (MulEquiv.subgroupCongr hf).trans (wildQuotientEquivMap W Q i).symm
  have ht : Function.Surjective (QuotientGroup.map (term (G := W) Q i) (term (G := W) Q 1)
      (MonoidHom.id W) (term_antitone Q hi)) :=
    QuotientGroup.map_surjective_of_surjective _ _ (MonoidHom.id W)
      (QuotientGroup.mk'_surjective (term (G := W) Q 1)) _
  exact ht.comp (e.surjective.comp (f.subgroupMap_surjective P))

/-- An ambient representative of `f g` gives the same representative in the first wild quotient. -/
theorem wildQuotientMarking_apply_of_eq (g : P) (w : W)
    (h : f (g : G) = QuotientGroup.mk' (ambientTerm W Q i) (w : H)) :
    wildQuotientMarking P W Q f hf hi g = QuotientGroup.mk' (term (G := W) Q 1) w := by
  let e := wildQuotientEquivMap W Q i
  let a := MulEquiv.subgroupCongr hf (f.subgroupMap P g)
  have ha : a = e (QuotientGroup.mk' (term (G := W) Q i) w) := by
    apply Subtype.ext
    exact h.trans (wildQuotientEquivMap_mk W Q i w).symm
  change QuotientGroup.map (term (G := W) Q i) (term (G := W) Q 1) (MonoidHom.id W)
    (term_antitone Q hi) (e.symm a) = _
  rw [ha, MulEquiv.symm_apply_apply]
  rfl

end ImageMarking

/-- Conjugation of two consecutive wild layers depends only on the first wild quotient. -/
theorem twoLayers_conj_mk_eq_of_same_quotient {G : Type*} [Group G]
    (Q i : ℕ) {w w' : G}
    (h : QuotientGroup.mk' (term (G := G) Q 1) w =
      QuotientGroup.mk' (term (G := G) Q 1) w')
    (x : term (G := G) Q i) :
    QuotientGroup.mk' ((term (G := G) Q (i + 2)).subgroupOf (term (G := G) Q i))
        (MulAut.conjNormal w x) =
      QuotientGroup.mk' _ (MulAut.conjNormal w' x) := by
  let N := (term (G := G) Q (i + 2)).subgroupOf (term (G := G) Q i)
  let d := w * (w')⁻¹
  let y := MulAut.conjNormal w' x
  have hd : d ∈ term (G := G) Q 1 := by
    simpa only [d, div_eq_mul_inv] using
      (QuotientGroup.eq_iff_div_mem (N := term (G := G) Q 1)).mp h
  have hc : ⁅d, (y : G)⁆ ∈ term (G := G) Q (i + 2) :=
    commutator_term_one_term_le Q i (Subgroup.commutator_mem_commutator hd y.property)
  have hfix : QuotientGroup.mk' N (MulAut.conjNormal d y) = QuotientGroup.mk' N y := by
    apply (QuotientGroup.eq_iff_div_mem (N := N)).mpr
    change (MulAut.conjNormal d y : G) / (y : G) ∈ term (G := G) Q (i + 2)
    rw [MulAut.conjNormal_apply, div_eq_mul_inv, ← commutatorElement_def]
    exact hc
  have hw : d * w' = w := by
    change w * w'⁻¹ * w' = w
    rw [mul_assoc, inv_mul_cancel, mul_one]
  change QuotientGroup.mk' N (MulAut.conjNormal w x) = QuotientGroup.mk' N y
  calc
    _ = QuotientGroup.mk' N (MulAut.conjNormal (d * w') x) := by rw [hw]
    _ = QuotientGroup.mk' N (MulAut.conjNormal d y) := by
      simp only [map_mul, MulAut.mul_apply, y]
    _ = _ := hfix

end JannsenWingberg.LowerQCentral
