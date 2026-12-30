/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.FiniteTwoLayerDescent
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Descent from a closed lower power–central term to a finite marked quotient -/

public section

namespace JannsenWingberg.LowerQCentral

open ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

variable {G H : Type*} [Group G] [Group H]

private theorem map_relativePower (n : ℕ) (f : G →* H) (D : Subgroup G) :
    (relativePower n D).map f = relativePower n (D.map f) := by
  rw [relativePower_eq_closure, relativePower_eq_closure, MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, (map_pow f x n).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x ^ n, ⟨x, hx, rfl⟩, map_pow f x n⟩

/-- A surjective homomorphism maps each lower power–central term onto the corresponding term. -/
theorem map_term_of_surjective (n i : ℕ) (f : G →* H) (hf : Function.Surjective f) :
    (term (G := G) n i).map f = term (G := H) n i := by
  induction i with
  | zero => rw [term_zero, term_zero, Subgroup.map_top, f.range_eq_top_of_surjective hf]
  | succ i hi =>
    rw [term_succ, term_succ, Subgroup.map_sup, map_relativePower, Subgroup.map_commutator,
      hi, Subgroup.map_top, f.range_eq_top_of_surjective hf]

/-- A quotient of the ambient group by a closed term over an open tame level descends
onto the corresponding finite stage whenever that tame preimage has the prescribed wild image. -/
theorem exists_ambientClosedTermDescent [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] [DiscreteTopology H] (n i : ℕ)
    (D E : OpenNormalSubgroup G) (f : G →ₜ* H) (hf : Function.Surjective f)
    (W : Subgroup H) [W.Normal] (hD : D.toSubgroup.map f.toMonoidHom = W)
    (hE : (E : Subgroup G) = (term (G := D.toSubgroup) n i).topologicalClosure.map
      D.toSubgroup.subtype) :
    ∃ q : G ⧸ (E : Subgroup G) →ₜ* H ⧸ ambientTerm W n i,
      Function.Surjective q ∧
      q.comp (quotientProj E) = (ProCGroups.ContinuousMonoidHom.quotientMk _).comp f := by
  let r : D.toSubgroup →* W :=
    (f.toMonoidHom.comp D.toSubgroup.subtype).codRestrict W
      (fun x => hD ▸ Subgroup.mem_map_of_mem f.toMonoidHom x.property)
  have hr : Function.Surjective r := by
    intro w
    obtain ⟨x, hx, he⟩ := show (w : H) ∈ D.toSubgroup.map f.toMonoidHom from hD.symm ▸ w.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have hmap : (term (G := D.toSubgroup) n i).map
      (f.toMonoidHom.comp D.toSubgroup.subtype) ≤ ambientTerm W n i := by
    change (term (G := D.toSubgroup) n i).map (W.subtype.comp r) ≤ ambientTerm W n i
    rw [← Subgroup.map_map, map_term_of_surjective n i r hr]
  have hcont : Continuous (f.toMonoidHom.comp D.toSubgroup.subtype) :=
    f.continuous.comp continuous_subtypeVal
  have hclosed := Subgroup.map_topologicalClosure_le_of_map_le hcont hmap (isClosed_discrete _)
  have hker : (E : Subgroup G) ≤ (ambientTerm W n i).comap f.toMonoidHom := by
    rw [hE]
    rintro _ ⟨x, hx, rfl⟩
    exact hclosed ⟨x, hx, rfl⟩
  let : DiscreteTopology (G ⧸ (E : Subgroup G)) := QuotientGroup.discreteTopology E.isOpen
  let q : G ⧸ (E : Subgroup G) →ₜ* H ⧸ ambientTerm W n i :=
    ⟨QuotientGroup.map (E : Subgroup G) (ambientTerm W n i) f.toMonoidHom hker,
      continuous_of_discreteTopology⟩
  have hq (x : G) : q (quotientProj E x) = QuotientGroup.mk' (ambientTerm W n i) (f x) := rfl
  refine ⟨q, ?_, ContinuousMonoidHom.ext hq⟩
  intro z
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (ambientTerm W n i) z
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨quotientProj E x, hq x⟩


section MarkedRealization

variable {A T Δ : Type*} [Group A] [TopologicalSpace A]
  [Group T] [TopologicalSpace T] [Group Δ]
  [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H] [DiscreteTopology H]

/-- A section-compatible realization of the original two ambient quotients
 descends to a prescribed finite quotient. Killing the tame level in that
 finite quotient gives the exact wild image, as well as the full tame marking. -/
theorem exists_markedInitialLayers_of_ambientLift
    (Q : ℕ) (πA : A →ₜ* T) (πG : G →ₜ* T)
    (sA : T →ₜ* A) (sG : T →ₜ* G)
    (hsA : πA.comp sA = ContinuousMonoidHom.id T)
    (hsG : πG.comp sG = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) (D D₁ D₂ : OpenNormalSubgroup G)
    (hD : D.toSubgroup = J.toSubgroup.comap πG.toMonoidHom)
    (hD₁ : D₁.toSubgroup = (term (G := D.toSubgroup) Q 1).topologicalClosure.map
      D.toSubgroup.subtype)
    (hD₂ : D₂.toSubgroup = (term (G := D.toSubgroup) Q 2).topologicalClosure.map
      D.toSubgroup.subtype)
    (f : G →ₜ* H) (hf : Function.Surjective f) (m : H →* Δ) (κH : T →* Δ)
    (hMark : ∀ x, m (f x) = κH (πG x))
    (hImage : D.toSubgroup.map f.toMonoidHom = m.ker)
    (hSection : ∀ t ∈ J.toSubgroup, f (sG t) = 1)
    (qAmbient : G ⧸ D₂.toSubgroup →ₜ* G ⧸ D₁.toSubgroup)
    (hAmbient : qAmbient.comp (quotientProj D₂) = quotientProj D₁)
    (κ₁ : G ⧸ D₁.toSubgroup →ₜ* T ⧸ J.toSubgroup)
    (hκ₁ : κ₁.comp (quotientProj D₁) = (quotientProj J).comp πG)
    (φ : A →ₜ* G ⧸ D₁.toSubgroup) (hφ : Function.Surjective φ)
    (hOver : κ₁.comp φ = (quotientProj J).comp πA)
    (hTame : ∀ t, φ (sA t) = quotientProj D₁ (sG t))
    (hLift : ∃ φ' : A →ₜ* G ⧸ D₂.toSubgroup, qAmbient.comp φ' = φ) :
    let W := m.ker
    let S := ambientTerm W Q
    let q₁ := QuotientGroup.mk' (S 1)
    ∃ r : A →ₜ* H ⧸ S 1, Function.Surjective r ∧
      πA.toMonoidHom.ker.map r.toMonoidHom = W.map q₁ ∧
      (∀ (g : A) (x : H), q₁ x = r g → m x = κH (πA g)) ∧
      ∃ r' : A →ₜ* H ⧸ S 2,
        (ambientTransition W Q (by decide : 1 ≤ 2)).comp r' = r := by
  intro W S q₁
  obtain ⟨d₁, hd₁, hComp₁⟩ :=
    exists_ambientClosedTermDescent Q 1 D D₁ f hf W hImage hD₁
  obtain ⟨d₂, _, hComp₂⟩ :=
    exists_ambientClosedTermDescent Q 2 D D₂ f hf W hImage hD₂
  let r := d₁.comp φ
  have hκ₁eval (x : G) : κ₁ (quotientProj D₁ x) = quotientProj J (πG x) :=
    DFunLike.congr_fun hκ₁ x
  have hOverEval (g : A) : κ₁ (φ g) = quotientProj J (πA g) :=
    DFunLike.congr_fun hOver g
  have hSectionEval (t : T) : πA (sA t) = t := DFunLike.congr_fun hsA t
  have hAmbientEval (x : G) : qAmbient (quotientProj D₂ x) = quotientProj D₁ x :=
    DFunLike.congr_fun hAmbient x
  have hRep₁ (x : G) : d₁ (quotientProj D₁ x) = q₁ (f x) :=
    DFunLike.congr_fun hComp₁ x
  have hRep₂ (x : G) : d₂ (quotientProj D₂ x) = QuotientGroup.mk' (S 2) (f x) :=
    DFunLike.congr_fun hComp₂ x
  have hW : S 1 ≤ W := by
    rintro _ ⟨w, _, rfl⟩
    exact w.property
  let μ : H ⧸ S 1 →* Δ := QuotientGroup.lift (S 1) m hW
  have hκHJ : J.toSubgroup ≤ κH.ker := by
    intro t ht
    have hst : πG (sG t) = t := DFunLike.congr_fun hsG t
    change κH t = 1
    rw [← hst, ← hMark, hSection t ht, map_one]
  let κHJ : T ⧸ J.toSubgroup →* Δ := QuotientGroup.lift J.toSubgroup κH hκHJ
  have hμ (x : G ⧸ D₁.toSubgroup) : μ (d₁ x) = κHJ (κ₁ x) := by
    obtain ⟨z, rfl⟩ := OpenNormalSubgroup.quotientProj_surjective D₁ x
    rw [hRep₁, hκ₁eval z]
    exact hMark z
  have hRMark (g : A) : μ (r g) = κH (πA g) := by
    change μ (d₁ (φ g)) = _
    rw [hμ, hOverEval g]
    rfl
  have hRTame (t : T) : r (sA t) = q₁ (f (sG t)) := by
    change d₁ (φ (sA t)) = _
    rw [hTame, hRep₁]
  have hWild : πA.toMonoidHom.ker.map r.toMonoidHom = W.map q₁ := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (S 1) (r g)
      refine ⟨x, ?_, hx⟩
      change m x = 1
      calc
        m x = μ (q₁ x) := rfl
        _ = μ (r g) := congrArg μ hx
        _ = κH (πA g) := hRMark g
        _ = 1 := by rw [show πA g = 1 from hg, map_one]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, hx, hfx⟩ := show w ∈ D.toSubgroup.map f.toMonoidHom from hImage.symm ▸ hw
      obtain ⟨g, hg⟩ := hφ (quotientProj D₁ x)
      have hgx : quotientProj J (πA g) = quotientProj J (πG x) := by
        rw [← hOverEval g, hg, hκ₁eval x]
      have hxJ : πG x ∈ J.toSubgroup := by
        change x ∈ J.toSubgroup.comap πG.toMonoidHom
        exact hD ▸ hx
      have hgJ : πA g ∈ J.toSubgroup := OpenNormalSubgroup.quotientProj_eq_one_iff.mp
        (hgx.trans (OpenNormalSubgroup.quotientProj_eq_one_iff.mpr hxJ))
      let a := g * (sA (πA g))⁻¹
      have ha : a ∈ πA.toMonoidHom.ker := by
        change πA (g * (sA (πA g))⁻¹) = 1
        rw [map_mul, map_inv, hSectionEval (πA g), mul_inv_cancel]
      refine ⟨a, ha, ?_⟩
      change r (g * (sA (πA g))⁻¹) = q₁ w
      rw [map_mul, map_inv, hRTame, hSection (πA g) hgJ, map_one,
        inv_one, mul_one]
      change d₁ (φ g) = q₁ w
      rw [hg, hRep₁]
      exact congrArg q₁ hfx
  have hTransition : (ambientTransition W Q (by decide : 1 ≤ 2)).comp d₂ =
      d₁.comp qAmbient := by
    apply ContinuousMonoidHom.ext
    intro x
    obtain ⟨z, rfl⟩ := OpenNormalSubgroup.quotientProj_surjective D₂ x
    change ambientTransition W Q (by decide : 1 ≤ 2) (d₂ (quotientProj D₂ z)) =
      d₁ (qAmbient (quotientProj D₂ z))
    rw [hRep₂, ambientTransition_mk, hAmbientEval z, hRep₁]
  obtain ⟨φ', hφ'⟩ := hLift
  refine ⟨r, hd₁.comp hφ, hWild, ?_, d₂.comp φ', ?_⟩
  · intro g x hx
    exact (congrArg μ hx).trans (hRMark g)
  · apply ContinuousMonoidHom.ext
    intro g
    have h := DFunLike.congr_fun hTransition (φ' g)
    change _ = d₁ (φ g)
    exact h.trans (congrArg d₁ (DFunLike.congr_fun hφ' g))

end MarkedRealization

end JannsenWingberg.LowerQCentral
