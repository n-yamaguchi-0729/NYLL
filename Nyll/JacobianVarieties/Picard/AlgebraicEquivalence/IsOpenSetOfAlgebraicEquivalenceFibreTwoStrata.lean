/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.IsOpenSetOfAlgebraicEquivalenceFibre

/-! # Algebraic equivalence on two fibre strata -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra AlgebraicGeometry

open scoped TensorProduct

namespace AlgebraicGeometry.RelPicard

theorem isOpen_setOf_isAlgEquivZero_fibre_of_twoStrata
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover)
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (Z₀ : Set ↥(Spec (CommRingCat.of R))) (hZ₀ : IsClosed Z₀)
    (hcut : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t) (k : Type u) [Field k] [IsAlgClosed k] (s : Spec
        (CommRingCat.of k) ⟶ T),
      IsAlgEquivZero (fibreAt c t s) (fibreModule c t s L.L) →
        ∀ 𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
          (Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s L.L)).H0 : ℤ) -
              Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s L.L)).H1 =
            (Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (𝟙_ (pullback c
              t).Modules))).H0 : ℤ) -
              Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (𝟙_ (pullback c
                t).Modules))).H1)
    (hoff : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t) (k : Type u) [Field k] [IsAlgClosed k] (s : Spec
        (CommRingCat.of k) ⟶ T),
      t (s (IsLocalRing.closedPoint k)) ∉ Z₀ →
      ∀ 𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
        (Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s L.L)).H0 : ℤ) -
            Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s L.L)).H1 =
          (Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (𝟙_ (pullback c
            t).Modules))).H0 : ℤ) -
            Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (𝟙_ (pullback c
              t).Modules))).H1 →
        IsAlgEquivZero (fibreAt c t s) (fibreModule c t s L.L))
    (hZ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t), ∃ U : Set T, IsOpen U ∧
        U ∩ (⇑t) ⁻¹' Z₀ = {x : T | t x ∈ Z₀ ∧ ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec
          (CommRingCat.of k) ⟶ T),
          Set.range ⇑s ⊆ {x} → IsAlgEquivZero (fibreAt c t s) (fibreModule c t s L.L)}) :
    ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t),
      IsOpen {x : T | ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
        Set.range ⇑s ⊆ {x} → IsAlgEquivZero (fibreAt c t s) (fibreModule c t s L.L)} := by
  intro T t _ L
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  obtain ⟨U, op, onClosed⟩ := hZ t L
  let Z := t ⁻¹' Z₀
  have closed : IsClosed Z := hZ₀.preimage t.continuous
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨W, hw, here, cmp⟩ := equalEulerNeighbourhood c t 𝒱 L.isInvertible
    (Scheme.Modules.IsInvertible.unit _) x (fun k _ _ s h => hcut t L k s (hx k s h))
  refine ⟨W ∩ (U ∪ Zᶜ), ?_, hw.inter (op.union closed.isOpen_compl), here, ?_⟩
  · rintro z ⟨hz, alt⟩ k _ _ s h
    by_cases onZ : z ∈ Z
    · have inside : z ∈ U ∩ t ⁻¹' Z₀ := ⟨Or.resolve_right alt (fun off => off onZ), onZ⟩
      rw [onClosed] at inside
      exact inside.2 k s h
    · have e : s (IsLocalRing.closedPoint k) = z := h ⟨_, rfl⟩
      obtain ⟨V, eq⟩ := cmp k s (e.symm ▸ hz)
      exact hoff t L k s (by rw [e]; exact onZ) V eq
  · by_cases onZ : x ∈ Z
    · have inside : x ∈ U ∩ t ⁻¹' Z₀ := by
        rw [onClosed]
        exact ⟨onZ, hx⟩
      exact Or.inl inside.1
    · exact Or.inr onZ

end AlgebraicGeometry.RelPicard
