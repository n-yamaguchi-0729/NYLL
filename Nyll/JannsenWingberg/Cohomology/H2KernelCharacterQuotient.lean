/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Nyll.GaloisCohomology.ProP.H2CentralExtensionClass
public import Nyll.ProCGroups.ProP.ContinuousH1
public import Nyll.JannsenWingberg.Cohomology.CocycleLiftTransport
import Nyll.GaloisCohomology.ProP.H2CocycleExtensionLinearLifts
import Nyll.GaloisCohomology.ProP.H2CocycleExtensionLiftDifference
import Nyll.GaloisCohomology.ProP.H2CocycleExtensionPullback
import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # Degree-two classes in the invariant kernel character quotient -/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open ClassFieldTower ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle

attribute [local instance] ZMod.addCommGroup continuousH1ZModModule

universe u v

variable {p : ℕ} {U : Type u} [Group U] [TopologicalSpace U]

/-- Continuous characters of a normal subgroup fixed by ambient conjugation. -/
def invariantKernelCharacters (p : ℕ) (N : Subgroup U) [N.Normal] :
    Submodule (ZMod p) (ContinuousH1ZMod (p := p) (G := N)) :=
  AddSubgroup.toZModSubmodule p
    { carrier := {χ | ∀ (g : U) (n : N),
        χ (Additive.ofMul (MulAut.conjNormal g n)) = χ (Additive.ofMul n)}
      zero_mem' := by
        intro g n
        rfl
      add_mem' := by
        intro χ ψ hχ hψ g n
        change χ _ + ψ _ = χ _ + ψ _
        rw [hχ g n, hψ g n]
      neg_mem' := by
        intro χ hχ g n
        change -χ _ = -χ _
        rw [hχ g n] }

/-- Restriction of an ambient continuous character to a normal subgroup. -/
def invariantKernelCharacterRestriction (p : ℕ) (N : Subgroup U) [N.Normal] :
    ContinuousH1ZMod (p := p) (G := U) →ₗ[ZMod p] invariantKernelCharacters p N :=
  AddMonoidHom.toZModLinearMap p
    { toFun := fun χ => by
        let f : ContinuousH1ZMod (p := p) (G := N) :=
          { toFun := fun n => χ (Additive.ofMul n.toMul.val)
            map_zero' := χ.map_zero
            map_add' := fun n m => χ.map_add (Additive.ofMul n.toMul.val)
              (Additive.ofMul m.toMul.val)
            continuous_toFun := χ.continuous_toFun.comp continuous_subtypeVal }
        refine ⟨f, ?_⟩
        intro g n
        change χ (Additive.ofMul (g * n.val * g⁻¹)) = χ (Additive.ofMul n.val)
        change χ (Additive.ofMul g + Additive.ofMul n.val + -(Additive.ofMul g)) = _
        rw [map_add, map_add, map_neg]
        abel
      map_zero' := Subtype.ext (ContinuousAddMonoidHom.ext fun _ => rfl)
      map_add' := fun _ _ => Subtype.ext (ContinuousAddMonoidHom.ext fun _ => rfl) }

variable {Z : Type v} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]

/-- The coefficient coordinate of a lift restricts to an invariant character on the actual
kernel of the map being lifted. -/
def invariantKernelCharacterOfLift (q : U →ₜ* Z)
    (z : trivialZModPCocyclesLifted p Z 2) (s : U →ₜ* H2CocycleExtension z)
    (hs : (H2CocycleExtension.projection z).comp s = q) :
    invariantKernelCharacters p q.toMonoidHom.ker := by
  let N := q.toMonoidHom.ker
  have hright (n : N) : (s (n : U)).right = 1 :=
    (DFunLike.congr_fun hs (n : U)).trans (MonoidHom.mem_ker.mp n.property)
  let f : ContinuousH1ZMod (p := p) (G := N) :=
    { toFun := fun n => (s n.toMul.val).left.down
      map_zero' := by
        change (s 1).left.down = 0
        rw [map_one]
        rfl
      map_add' := fun n m => by
        change (s (n.toMul.val * m.toMul.val)).left.down =
          (s n.toMul.val).left.down + (s m.toMul.val).left.down
        rw [map_mul]
        change ((s n.toMul.val).left + (s m.toMul.val).left +
          normalizedCocycle z (s n.toMul.val).right (s m.toMul.val).right).down = _
        rw [hright n.toMul, normalizedCocycle_one_left, add_zero]
        rfl
      continuous_toFun := continuous_uliftDown.comp (continuous_fst.comp
        ((H2CocycleExtension.toProdHomeomorph z).continuous.comp
          (s.continuous_toFun.comp continuous_subtypeVal))) }
  refine ⟨f, ?_⟩
  intro g n
  have hcentral : s (n : U) ∈ Subgroup.center (H2CocycleExtension z) :=
    H2CocycleExtension.kernel_le_center z (hright n)
  have hc : s (g * (n : U) * g⁻¹) = s (n : U) := by
    rw [map_mul, map_mul, map_inv, (Subgroup.mem_center_iff.mp hcentral) (s g),
      mul_assoc, mul_inv_cancel, mul_one]
  exact congrArg (fun x : H2CocycleExtension z => x.left.down) hc

private theorem invariantKernelCharacterOfLift_eq_mkQ (q : U →ₜ* Z)
    (z : trivialZModPCocyclesLifted p Z 2) (s t : U →ₜ* H2CocycleExtension z)
    (hs : (H2CocycleExtension.projection z).comp s = q)
    (ht : (H2CocycleExtension.projection z).comp t = q) :
    let m := (invariantKernelCharacterRestriction p q.toMonoidHom.ker).range.mkQ
    m (invariantKernelCharacterOfLift q z s hs) = m (invariantKernelCharacterOfLift q z t ht) := by
  intro m
  apply (Submodule.Quotient.eq _).2
  refine ⟨h1OfCharacter (H2CocycleExtension.liftDifference z s t (hs.trans ht.symm)), ?_⟩
  apply Subtype.ext
  ext n
  rfl

private theorem eq_zero_of_invariantKernelCharacterOfLift_mem_range
    [CompactSpace U] [T2Space Z] [LocallyCompactSpace Z]
    (q : U →ₜ* Z) (hq : Function.Surjective q) (z : trivialZModPCocyclesLifted p Z 2)
    (s : U →ₜ* H2CocycleExtension z)
    (hs : (H2CocycleExtension.projection z).comp s = q)
    (hx : invariantKernelCharacterOfLift q z s hs ∈
      (invariantKernelCharacterRestriction p q.toMonoidHom.ker).range) :
    ContinuousCohomology.π (trivialZModPLifted p Z) 2 z = 0 := by
  let N := q.toMonoidHom.ker
  obtain ⟨χ, hχ⟩ := hx
  let t := H2CocycleExtension.twistByCharacter z s (characterOfH1 χ)
  have ht : (H2CocycleExtension.projection z).comp t = q :=
    (H2CocycleExtension.twistByCharacter_projection z s (characterOfH1 χ)).trans hs
  have hker : N ≤ t.toMonoidHom.ker := by
    intro n hn
    apply MonoidHom.mem_ker.mpr
    apply H2CocycleExtension.ext
    · apply ULift.ext
      change (s n).left.down - χ (Additive.ofMul n) = 0
      exact sub_eq_zero.mpr (congrArg
        (fun c : invariantKernelCharacters p N => c.val (Additive.ofMul ⟨n, hn⟩)) hχ).symm
    · exact (DFunLike.congr_fun ht n).trans (MonoidHom.mem_ker.mp hn)
  let e₀ := QuotientGroup.quotientKerEquivOfSurjective q.toMonoidHom hq
  let q₀ := ProCGroups.QuotientGroup.liftₜ N q le_rfl
  let e : (U ⧸ N) ≃ₜ* Z := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    e₀.toMonoidHom q₀.continuous_toFun e₀.bijective
  let t₀ := ProCGroups.QuotientGroup.liftₜ N t hker
  apply (exists_integralCocycleSection_iff_class_eq_zero z).mp
  refine ⟨t₀.comp (ContinuousMonoidHom.ofClass e.symm), ?_⟩
  ext a
  obtain ⟨b, rfl⟩ := hq a
  have he : e.symm (q b) = QuotientGroup.mk' N b := e.symm_apply_eq.mpr rfl
  change H2CocycleExtension.projection z (t₀ (e.symm (q b))) = q b
  rw [he]
  exact DFunLike.congr_fun ht b

/-- With arbitrary cyclic coefficients, degree-two classes inject into the
invariant character quotient of the actual kernel. The value is computed from
every cocycle lift, without a linear choice of cocycle representatives. -/
theorem exists_injective_integralH2ToKernelCharacterQuotient
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [IsTopologicalGroup U] [CompactSpace U] [T2Space Q]
    [LocallyCompactSpace U] [LocallyCompactSpace Q]
    (q : U →ₜ* Q) (hq : Function.Surjective q)
    (hU : ∀ x : continuousCohomologyZModPLifted p U 2, x = 0) :
    let N := q.toMonoidHom.ker
    let R := (invariantKernelCharacterRestriction p N).range
    ∃ L : continuousCohomologyZModPLifted p Q 2 →ₗ[ZMod p]
        (invariantKernelCharacters p N ⧸ R),
      Function.Injective L ∧ ∀ (z : trivialZModPCocyclesLifted p Q 2)
        (s : U →ₜ* H2CocycleExtension z)
        (hs : (H2CocycleExtension.projection z).comp s = q),
        L (ContinuousCohomology.π (trivialZModPLifted p Q) 2 z) =
          R.mkQ (invariantKernelCharacterOfLift q z s hs) := by
  classical
  intro N R
  have hπ := PresentationH2Aux.homologyπ_surjective (trivialZModPLifted p Q) 2
  choose z hz using hπ
  have hLift (x : continuousCohomologyZModPLifted p Q 2) :
      ∃ s : U →ₜ* H2CocycleExtension (z x),
        (H2CocycleExtension.projection (z x)).comp s = q := by
    obtain ⟨t, ht⟩ :=
      (exists_integralCocycleSection_iff_class_eq_zero (pulledBackH2Cocycle q (z x))).mpr (hU _)
    refine ⟨(H2CocycleExtension.pullbackToOriginal q (z x)).comp t, ?_⟩
    apply ContinuousMonoidHom.ext
    intro a
    exact congrArg q (DFunLike.congr_fun ht a)
  choose s hs using hLift
  let k (x : continuousCohomologyZModPLifted p Q 2) :=
    invariantKernelCharacterOfLift q (z x) (s x) (hs x)
  have hvalue (w : trivialZModPCocyclesLifted p Q 2)
      (t : U →ₜ* H2CocycleExtension w)
      (ht : (H2CocycleExtension.projection w).comp t = q) :
      R.mkQ (k (ContinuousCohomology.π (trivialZModPLifted p Q) 2 w)) =
        R.mkQ (invariantKernelCharacterOfLift q w t ht) := by
    let x := ContinuousCohomology.π (trivialZModPLifted p Q) 2 w
    obtain ⟨s', hs', hleft⟩ := exists_cocycleLift_of_class_eq q
      (z := z x) (w := w) (hz x) (s x) (hs x)
    have hKernel : invariantKernelCharacterOfLift q w s' hs' = k x := by
      apply Subtype.ext
      apply ContinuousAddMonoidHom.ext
      intro n
      exact congrArg ULift.down (hleft n.toMul)
    exact (congrArg R.mkQ hKernel).symm.trans
      (invariantKernelCharacterOfLift_eq_mkQ q w s' t hs' ht)
  have hAdd (x y : continuousCohomologyZModPLifted p Q 2) :
      R.mkQ (k (x + y)) = R.mkQ (k x) + R.mkQ (k y) := by
    let hxy := (hs x).trans (hs y).symm
    let t := H2CocycleExtension.addLift (z x) (z y) (z x + z y) rfl (s x) (s y) hxy
    let ht := (H2CocycleExtension.addLift_projection
      (z x) (z y) (z x + z y) rfl (s x) (s y) hxy).trans (hs x)
    have hv := hvalue (z x + z y) t ht
    rw [map_add, hz, hz] at hv
    have hKernel : invariantKernelCharacterOfLift q (z x + z y) t ht = k x + k y := by
      apply Subtype.ext
      apply ContinuousAddMonoidHom.ext
      intro n
      rfl
    exact hv.trans ((congrArg R.mkQ hKernel).trans (map_add R.mkQ (k x) (k y)))
  let a := AddMonoidHom.mk' (fun x => R.mkQ (k x)) hAdd
  let L := a.toZModLinearMap p
  refine ⟨L, ?_, hvalue⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hx' : k x ∈ R := (Submodule.Quotient.mk_eq_zero R).mp hx
  exact (hz x).symm.trans
    (eq_zero_of_invariantKernelCharacterOfLift_mem_range q hq (z x) (s x) (hs x) hx')

/-- If the source has vanishing continuous degree-two cohomology, the target degree-two
classes inject linearly into the invariant character quotient of the actual kernel. The
value of a class is the coefficient character of any lift of its cocycle extension. -/
theorem exists_injective_h2ToKernelCharacterQuotient
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [IsTopologicalGroup U] [CompactSpace U] [T2Space Q]
    [LocallyCompactSpace U] [LocallyCompactSpace Q]
    [Fact p.Prime] (q : U →ₜ* Q) (hq : Function.Surjective q)
    (hU : ∀ x : continuousCohomologyZModPLifted p U 2, x = 0) :
    let N := q.toMonoidHom.ker
    let R := (invariantKernelCharacterRestriction p N).range
    ∃ L : continuousCohomologyZModPLifted p Q 2 →ₗ[ZMod p]
        (invariantKernelCharacters p N ⧸ R),
      Function.Injective L ∧ ∀ (x : continuousCohomologyZModPLifted p Q 2)
        (s : U →ₜ* DegreeTwoCentralExtension x)
        (hs : (H2CocycleExtension.projection (degreeTwoCocycleRepresentative x)).comp s = q),
        L x = R.mkQ (invariantKernelCharacterOfLift q (degreeTwoCocycleRepresentative x) s hs) := by
  intro N R
  obtain ⟨L, hL, hFormula⟩ := exists_injective_integralH2ToKernelCharacterQuotient q hq hU
  refine ⟨L, hL, ?_⟩
  intro x s hs
  have h := hFormula (degreeTwoCocycleRepresentative x) s hs
  rw [degreeTwoCocycleRepresentative_π] at h
  exact h

end JannsenWingberg

end
