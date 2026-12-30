/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.JannsenWingberg.Lifting.LowerQCentral
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerActions
public import Nyll.JannsenWingberg.Presentation.ModelTame
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.ProP.FrattiniPowers
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The same second model quotient inside the ambient quotient -/

public section

namespace JannsenWingberg

open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

variable {G T : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group T] [TopologicalSpace T]
variable (Q : ℕ+) (π : G →ₜ* T) (J : OpenNormalSubgroup T)

/-- The second quotient of the marked tame preimage embeds into the specified
ambient second quotient. Its value on every representative is the original
ambient quotient projection. -/
theorem exists_integralSecondLayerAmbientEmbedding
    (D₂ : OpenNormalSubgroup G)
    (hD₂ : D₂.toSubgroup = let X := (markedPreimage π J).toSubgroup
      (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure.map X.subtype) :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∃ ιC : X ⧸ N →ₜ* (G ⧸ D₂.toSubgroup),
      Function.Injective ιC ∧
      ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) := by
  intro X N inst j
  have hKer : X.subtype.ker ≤ N := by
    rw [Subgroup.ker_subtype]
    exact bot_le
  have hPreimage : D₂.toSubgroup.comap X.subtype = N :=
    ProCGroups.QuotientGroup.comap_eq_of_map_eq_of_ker_le
      (N := N) (M := D₂.toSubgroup) X.subtype hD₂.symm hKer
  let ιC : X ⧸ N →ₜ* (G ⧸ D₂.toSubgroup) :=
    ProCGroups.QuotientGroup.mapContinuousMonoidHom
      (ProCGroups.ContinuousMonoidHom.subtype X) hPreimage.symm.le
  refine ⟨ιC, ?_, ?_⟩
  · exact (QuotientGroup.map_injective_iff (N := N) (M := D₂.toSubgroup)
      (f := X.subtype) hPreimage.symm.le).mpr hPreimage.le
  · apply ContinuousMonoidHom.ext
    intro x
    exact ProCGroups.QuotientGroup.mapContinuousMonoidHom_apply_mk
      (ProCGroups.ContinuousMonoidHom.subtype X) hPreimage.symm.le x

/-- The kernel of the same second-to-first map is the actual kernel of the
ambient transition. The equivalence is the restriction of the previously
constructed ambient embedding, with its original representative formula. -/
theorem exists_integralSecondLayerAmbientKernelEquiv
    {V : Type*} [Group V] [TopologicalSpace V]
    (D₁ D₂ : OpenNormalSubgroup G)
    (hD₁ : D₁.toSubgroup = let X := (markedPreimage π J).toSubgroup
      (ClassFieldTower.ProP.closedPowerCommutator (Q : ℕ) X).map X.subtype) :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (r : X →ₜ* V),
      r.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator (Q : ℕ) X →
    ∀ (q₂ : X ⧸ N →ₜ* V), q₂.comp j = r →
    ∀ (ιC : X ⧸ N →ₜ* (G ⧸ D₂.toSubgroup)), Function.Injective ιC →
      ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) →
    ∀ (qAmbient : (G ⧸ D₂.toSubgroup) →ₜ* (G ⧸ D₁.toSubgroup)),
      qAmbient.comp (quotientProj D₂) = quotientProj D₁ →
    ∃ eB : q₂.toMonoidHom.ker ≃* qAmbient.toMonoidHom.ker,
      ∀ b, (eB b).val = ιC b.val := by
  intro X N inst j r hKer q₂ hqr ιC hι hRep qAmbient hTransition
  have hMap : r.toMonoidHom.ker.map X.subtype = D₁.toSubgroup := by
    rw [hKer]
    exact hD₁.symm
  have hSubtypeKer : X.subtype.ker ≤ r.toMonoidHom.ker := by
    rw [Subgroup.ker_subtype]
    exact bot_le
  have hPreimage : D₁.toSubgroup.comap X.subtype = r.toMonoidHom.ker :=
    ProCGroups.QuotientGroup.comap_eq_of_map_eq_of_ker_le X.subtype hMap hSubtypeKer
  have hQx (x : X) : q₂ (j x) = r x := DFunLike.congr_fun hqr x
  have hIx (x : X) : ιC (j x) = quotientProj D₂ x.val := DFunLike.congr_fun hRep x
  have hAg (g : G) : qAmbient (quotientProj D₂ g) = quotientProj D₁ g :=
    DFunLike.congr_fun hTransition g
  have hMem (x : X) : x.val ∈ D₁.toSubgroup ↔ r x = 1 := by
    change x ∈ D₁.toSubgroup.comap X.subtype ↔ x ∈ r.toMonoidHom.ker
    rw [hPreimage]
  have hMembership (c : X ⧸ N) : qAmbient (ιC c) = 1 ↔ q₂ c = 1 := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N c
    change qAmbient (ιC (j x)) = 1 ↔ q₂ (j x) = 1
    rw [hIx, hAg, hQx]
    exact (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff (U := D₁)).trans
      (hMem x)
  let k : q₂.toMonoidHom.ker →* qAmbient.toMonoidHom.ker :=
    (ιC.toMonoidHom.comp q₂.toMonoidHom.ker.subtype).codRestrict
      qAmbient.toMonoidHom.ker (fun b => (hMembership b.val).mpr b.property)
  have hkInjective : Function.Injective k := by
    intro x y hxy
    apply Subtype.ext
    exact hι (congrArg Subtype.val hxy)
  have hkSurjective : Function.Surjective k := by
    intro b
    obtain ⟨g, hg⟩ := ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective D₂ b.val
    have hgD : g ∈ D₁.toSubgroup :=
      ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mp
        ((hAg g).symm.trans ((congrArg qAmbient hg).trans b.property))
    rw [← hMap] at hgD
    obtain ⟨x, hx, hxg⟩ := hgD
    let bx : q₂.toMonoidHom.ker := ⟨j x, (hQx x).trans hx⟩
    refine ⟨bx, Subtype.ext ?_⟩
    change ιC (j x) = b.val
    exact (hIx x).trans ((congrArg (quotientProj D₂) hxg).trans hg)
  refine ⟨MulEquiv.ofBijective k ⟨hkInjective, hkSurjective⟩, ?_⟩
  intro b
  rfl

/-- The same ambient embedding carries the actual action of every original
ambient element to conjugation in its actual second quotient. -/
theorem integralSecondLayerAmbientEmbedding_conjugation
    (D₂ : OpenNormalSubgroup G) :
    let X := (markedPreimage π J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (ιC : X ⧸ N →ₜ* G ⧸ D₂.toSubgroup),
      ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) →
    ∀ (g : G) (c : X ⧸ N),
      ιC (secondLayerAmbientConjugation Q π J g c) =
        MulAut.conj (quotientProj D₂ g) (ιC c) := by
  intro X N instNormal j ιC hRep g c
  have hIx (x : X) : ιC (j x) = quotientProj D₂ x.val := DFunLike.congr_fun hRep x
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N c
  calc
    ιC (secondLayerAmbientConjugation Q π J g (j x)) =
        ιC (j (MulAut.conjNormal g x)) :=
      congrArg ιC (secondLayerAmbientConjugation_apply_mk Q π J g x)
    _ = quotientProj D₂ (MulAut.conjNormal g x).val := hIx _
    _ = MulAut.conj (quotientProj D₂ g) (ιC (j x)) := by
      rw [MulAut.conjNormal_apply, MulAut.conj_apply, hIx]
      simp only [map_mul, map_inv]

end JannsenWingberg

namespace JannsenWingberg.Model

open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

/-- The second quotient of the marked tame preimage embeds into the specified
ambient second quotient. Its value on every representative is the original
ambient quotient projection. -/
theorem exists_modelSecondLayerAmbientEmbedding
    (D₂ : OpenNormalSubgroup (Carrier p h))
    (hD₂ : D₂.toSubgroup = let X := (markedPreimage (tameProjection p h) J).toSubgroup
      (LowerQCentral.term (G := X) p 2).topologicalClosure.map X.subtype) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∃ ιC : X ⧸ N →ₜ* (Carrier p h ⧸ D₂.toSubgroup),
      Function.Injective ιC ∧
      ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) := by
  exact exists_integralSecondLayerAmbientEmbedding
    ⟨p, (Fact.out : p.Prime).pos⟩ (tameProjection p h) J D₂ hD₂

/-- The kernel of the same second-to-first map is the actual kernel of the
ambient transition. The equivalence is the restriction of the previously
constructed ambient embedding, with its original representative formula. -/
theorem exists_modelSecondLayerAmbientKernelEquiv
    {V : Type*} [Group V] [TopologicalSpace V]
    (D₁ D₂ : OpenNormalSubgroup (Carrier p h))
    (hD₁ : D₁.toSubgroup = let X := (markedPreimage (tameProjection p h) J).toSubgroup
      (ClassFieldTower.ProP.closedPowerCommutator p X).map X.subtype) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (r : X →ₜ* V),
      r.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator p X →
    ∀ (q₂ : X ⧸ N →ₜ* V), q₂.comp j = r →
    ∀ (ιC : X ⧸ N →ₜ* (Carrier p h ⧸ D₂.toSubgroup)), Function.Injective ιC →
      ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) →
    ∀ (qAmbient : (Carrier p h ⧸ D₂.toSubgroup) →ₜ* (Carrier p h ⧸ D₁.toSubgroup)),
      qAmbient.comp (quotientProj D₂) = quotientProj D₁ →
    ∃ eB : q₂.toMonoidHom.ker ≃* qAmbient.toMonoidHom.ker,
      ∀ b, (eB b).val = ιC b.val := by
  exact exists_integralSecondLayerAmbientKernelEquiv
    ⟨p, (Fact.out : p.Prime).pos⟩ (tameProjection p h) J D₁ D₂ hD₁

/-- The same embedding carries the original tame conjugation on the second
model quotient to conjugation in the ambient quotient. -/
theorem modelSecondLayerAmbientEmbedding_tameConjugation
    (D₂ : OpenNormalSubgroup (Carrier p h)) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (ιC : X ⧸ N →ₜ* (Carrier p h ⧸ D₂.toSubgroup)),
      ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) →
    ∀ (t : TamePresentation.Carrier p) (c : X ⧸ N),
      ιC (secondLayerTameConjugation p h J t c) =
        MulAut.conj (quotientProj D₂ (tameSection p h t)) (ιC c) := by
  intro X N inst j ιC hRep t c
  have hIx (x : X) : ιC (j x) = quotientProj D₂ x.val := DFunLike.congr_fun hRep x
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N c
  calc
    ιC (secondLayerTameConjugation p h J t (j x)) =
        ιC (j (MulAut.conjNormal (tameSection p h t) x)) :=
      congrArg ιC (secondLayerTameConjugation_apply_mk p h J t x)
    _ = quotientProj D₂ (MulAut.conjNormal (tameSection p h t) x).val := hIx _
    _ = MulAut.conj (quotientProj D₂ (tameSection p h t)) (ιC (j x)) := by
      rw [MulAut.conjNormal_apply, MulAut.conj_apply, hIx]
      simp only [map_mul, map_inv]

/-- On the center of the same second quotient, conjugation by an arbitrary
ambient model element is the original tame conjugation of its marked image. -/
theorem modelSecondLayerAmbientEmbedding_conjugation_of_mem_center
    (D₂ : OpenNormalSubgroup (Carrier p h)) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (ιC : X ⧸ N →ₜ* (Carrier p h ⧸ D₂.toSubgroup)),
      ιC.comp j = (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X) →
    ∀ (g : Carrier p h) (c : X ⧸ N), c ∈ Subgroup.center (X ⧸ N) →
      MulAut.conj (quotientProj D₂ g) (ιC c) =
        ιC (secondLayerTameConjugation p h J (tameProjection p h g) c) := by
  intro X N inst j ιC hRep g c hc
  let t := tameProjection p h g
  have hSection : tameProjection p h (tameSection p h t) = t :=
    DFunLike.congr_fun (tameProjection_comp_tameSection p h) t
  let x : X := ⟨(tameSection p h t)⁻¹ * g, by
    change tameProjection p h ((tameSection p h t)⁻¹ * g) ∈ J.toSubgroup
    rw [map_mul, map_inv, hSection]
    change t⁻¹ * t ∈ J.toSubgroup
    rw [inv_mul_cancel]
    exact J.toSubgroup.one_mem⟩
  have hDecomp : g = tameSection p h t * x.val := by
    change g = tameSection p h t * ((tameSection p h t)⁻¹ * g)
    rw [mul_inv_cancel_left]
  have hIx (y : X) : ιC (j y) = quotientProj D₂ y.val := DFunLike.congr_fun hRep y
  have hG : quotientProj D₂ g = quotientProj D₂ (tameSection p h t) * ιC (j x) := by
    rw [hIx]
    exact (congrArg (quotientProj D₂) hDecomp).trans (map_mul (quotientProj D₂) _ _)
  have hCenter : MulAut.conj (j x) c = c := by
    rw [MulAut.conj_apply, Subgroup.mem_center_iff.mp hc (j x), mul_inv_cancel_right]
  have hInner : MulAut.conj (ιC (j x)) (ιC c) = ιC c := by
    calc
      MulAut.conj (ιC (j x)) (ιC c) = ιC (MulAut.conj (j x) c) := by
        simp only [MulAut.conj_apply, map_mul, map_inv]
      _ = ιC c := congrArg ιC hCenter
  calc
    MulAut.conj (quotientProj D₂ g) (ιC c) =
        MulAut.conj (quotientProj D₂ (tameSection p h t))
          (MulAut.conj (ιC (j x)) (ιC c)) := by
      rw [hG, map_mul, MulAut.mul_apply]
    _ = MulAut.conj (quotientProj D₂ (tameSection p h t)) (ιC c) :=
      congrArg (MulAut.conj (quotientProj D₂ (tameSection p h t))) hInner
    _ = ιC (secondLayerTameConjugation p h J t c) :=
      (modelSecondLayerAmbientEmbedding_tameConjugation p h J D₂ ιC hRep t c).symm

end JannsenWingberg.Model
