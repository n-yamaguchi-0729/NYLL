/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.TameCupEvaluation

/-! # Descent of the vector faces to the model open subgroup -/

public section

open ProCGroups ProCGroups.Presentations ProCGroups.WreathProducts

namespace JannsenWingberg

/-- For a compact group quotient by one closed normal relator, a determinant
wreath lift with central relator descends in both vector coordinates. Evaluation
on the subgroup fixing the identity index gives actual continuous characters. -/
theorem exists_relatorQuotient_faceCharacters
    {E₀ G T Δ R : Type*} [Group E₀] [TopologicalSpace E₀] [IsTopologicalGroup E₀]
    [CompactSpace E₀] [Group G] [TopologicalSpace G] [T2Space G]
    [Group T] [Group Δ] [MulAction T Δ] [TopologicalSpace T]
    [CommRing R] {half : R} [TopologicalSpace (Multiplicative R)]
    [TopologicalSpace (PermutationalWreathProduct (Heisenberg half) Δ T)]
    [DiscreteTopology (PermutationalWreathProduct (Heisenberg half) Δ T)]
    (π : E₀ →ₜ* G) (hπ : Function.Surjective π) (r : E₀)
    (hπker : π.toMonoidHom.ker = closedNormalClosure ({r} : Set E₀))
    (q : G →ₜ* T) (κ : T →* Δ)
    (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (θ : E₀ →ₜ* PermutationalWreathProduct (Heisenberg half) Δ T)
    (hproj : ∀ x, (θ x).right = q (π x)) (c : Δ → R)
    (hθ : θ r = SemidirectProduct.inl
      (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd (c z)))) :
    let Z := (κ.comp q.toMonoidHom).ker
    ∃ a b : Z →ₜ* Multiplicative R, ∀ u : Z.comap π.toMonoidHom,
      let x : Z := ⟨π u.val, u.property⟩
      (a x).toAdd = ((θ u.val).left 1).first ∧ (b x).toAdd = ((θ u.val).left 1).second := by
  intro Z
  let A := Multiplicative (R × R)
  let E := PermutationalWreathProduct A Δ T
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let v : Heisenberg half →* A :=
    { toFun := fun x => Multiplicative.ofAdd (x.first, x.second)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let F : PermutationalWreathProduct (Heisenberg half) Δ T →ₜ* E :=
    ⟨permutationalWreathProductMapLeft v, continuous_of_discreteTopology⟩
  let φ := F.comp θ
  have hker : π.toMonoidHom.ker ≤ φ.toMonoidHom.ker := by
    rw [hπker]
    apply closedNormalClosure_le_closed_normal (ContinuousMonoidHom.isClosed_ker φ)
    intro x hx
    apply MonoidHom.mem_ker.mpr
    change F (θ x) = 1
    rw [Set.mem_singleton_iff.mp hx, hθ]
    rfl
  let e := QuotientGroup.quotientKerEquivOfSurjective π.toMonoidHom hπ
  let Ψ := (QuotientGroup.lift π.toMonoidHom.ker φ.toMonoidHom hker).comp e.symm.toMonoidHom
  have hΨ (u : E₀) : Ψ (π u) = φ u := by
    change QuotientGroup.lift π.toMonoidHom.ker φ.toMonoidHom hker (e.symm (π u)) = φ u
    have he : e (QuotientGroup.mk' π.toMonoidHom.ker u) = π u := rfl
    rw [← he, e.symm_apply_apply]
    rfl
  have hquot : Topology.IsQuotientMap π := π.continuous_toFun.isClosedMap.isQuotientMap
    π.continuous_toFun hπ
  let ψ : G →ₜ* E :=
    ⟨Ψ, hquot.continuous_iff.mpr (φ.continuous_toFun.congr fun u => (hΨ u).symm)⟩
  have hψ (x : G) : (ψ x).right = q x := by
    obtain ⟨u, rfl⟩ := hπ x
    change (Ψ (π u)).right = q (π u)
    rw [hΨ]
    exact hproj u
  let b : Z →ₜ* A :=
    { toFun := fun x => (ψ x.val).left 1
      map_one' := by
        change (ψ 1).left 1 = 1
        rw [map_one]
        rfl
      map_mul' := fun x y => by
        have hx : κ (ψ x.val).right = 1 := by
          rw [hψ]
          exact MonoidHom.mem_ker.mp x.property
        change (ψ (x.val * y.val)).left 1 = (ψ x.val).left 1 * (ψ y.val).left 1
        rw [map_mul, permutationalWreathProduct_mul_left_apply, hTranslate, hx, mul_one]
      continuous_toFun :=
        (continuous_of_discreteTopology (f := fun w : E => w.left 1)).comp
          (ψ.continuous_toFun.comp continuous_subtypeVal) }
  let first : A →ₜ* Multiplicative R :=
    { toFun := fun x => Multiplicative.ofAdd x.toAdd.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_of_discreteTopology }
  let second : A →ₜ* Multiplicative R :=
    { toFun := fun x => Multiplicative.ofAdd x.toAdd.2
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_of_discreteTopology }
  refine ⟨first.comp b, second.comp b, ?_⟩
  intro u
  change ((Ψ (π u.val)).left (1 : Δ)).toAdd.1 = ((θ u.val).left 1).first ∧
    ((Ψ (π u.val)).left (1 : Δ)).toAdd.2 = ((θ u.val).left 1).second
  rw [hΨ]
  exact ⟨rfl, rfl⟩


namespace Model

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable {T Δ R : Type*} [Group T] [Group Δ] [MulAction T Δ] [TopologicalSpace T]
variable [CommRing R] {half : R} [TopologicalSpace (Multiplicative R)]

local notation "W[" half ", " Δ ", " T "]" => PermutationalWreathProduct (Heisenberg half) Δ T

variable [TopologicalSpace W[half, Δ, T]] [DiscreteTopology W[half, Δ, T]]

/-- The two vector faces of the relative determinant lift descend to continuous characters
of the actual marked model open subgroup when the relative wild relator has central image. -/
theorem exists_tamePreimage_faceCharacters
    (q : TamePresentation.Carrier p →ₜ* T)
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (θ : RelativeFree p →ₜ* W[half, Δ, T])
    (hproj : ∀ x, (θ x).right = q (tameProjection p h (fromRelativeFree p h x)))
    (c : Δ → R)
    (hθ : θ (ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h)) =
      SemidirectProduct.inl (fun z => Heisenberg.centralInclusion (Multiplicative.ofAdd (c z)))) :
    let Z := ((κ.comp q.toMonoidHom).comp (tameProjection p h).toMonoidHom).ker
    ∃ a b : Z →ₜ* Multiplicative R, ∀ u : Z.comap (fromRelativeFree p h).toMonoidHom,
      let x : Z := ⟨fromRelativeFree p h u.val, u.property⟩
      (a x).toAdd = ((θ u.val).left 1).first ∧ (b x).toAdd = ((θ u.val).left 1).second := by
  exact exists_relatorQuotient_faceCharacters
    (fromRelativeFree p h) (fromRelativeFree_surjective p h)
    (ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h))
    (fromRelativeFree_ker p h) (q.comp (tameProjection p h)) κ hTranslate θ hproj c hθ

end Model

end JannsenWingberg
