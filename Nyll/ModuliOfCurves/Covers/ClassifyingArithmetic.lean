/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.ClassifyingProjection
public import Nyll.ModuliOfCurves.Covers.ArithmeticBase

/-!
# The arithmetic exact sequence of BG for a constant finite group

At the trivial torsor the fundamental group over a field k is the
direct product of the inertia group G and the absolute Galois group
of k. The statement identifies the homomorphism induced by the
structural morphism and gives its kernel and a continuous section.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.ClassifyingStack

open CategoryTheory AlgebraicGeometry

universe u

variable (B : BigFppfSite.{u}) (k : Type u) [Field k] (hk : B.Contains (Spec (.of k)))
  (G : Type u) [Group G] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (z : Spec (.of Ω) ⟶ Spec (.of k))
  (L : Type u) [Field L] [Algebra k L] [IsSepClosure k L]

local notation "S" => Spec (CommRingCat.of k)
local notation "H" => BigFppfOver.toScheme B S hk
local notation "d" => baseTest B S hk

/-- The homomorphism to the absolute Galois group induced by BG over k. -/
def arithmeticProjection : Aut (fiberAt B k hk G z) →ₜ* (L ≃ₐ[k] L) :=
  (ContinuousMonoidHom.ofClass (Cover.fieldGroup B k hk L z).symm).comp
    (projection B k hk G z)

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- The two factors, inertia first and arithmetic second, as a topological group. -/
def arithmeticGroup : G × (L ≃ₐ[k] L) ≃ₜ* Aut (fiberAt B k hk G z) := by
  let e := Cover.fieldGroup B k hk L z
  let p : G × (L ≃ₐ[k] L) ≃ₜ* G × Aut (Cover.fiber H d z) :=
    { toMulEquiv := MulEquiv.prodCongr (MulEquiv.refl G) e.toMulEquiv
      continuous_toFun := continuous_fst.prodMk (e.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd) }
  exact p.trans (productGroup B k hk G z)

theorem arithmeticProjection_apply (g : G) (γ : L ≃ₐ[k] L) :
    arithmeticProjection B k hk G z L (arithmeticGroup B k hk G z L (g, γ)) = γ := by
  change (Cover.fieldGroup B k hk L z).symm
    (projection B k hk G z (productGroup B k hk G z (g, Cover.fieldGroup B k hk L z γ))) = γ
  rw [projection_product, ContinuousMulEquiv.symm_apply_apply]

/-- The inertia inclusion is defined independently of the choice of separable closure. -/
def inertiaHom : G →ₜ* Aut (fiberAt B k hk G z) :=
  (ContinuousMonoidHom.ofClass (productGroup B k hk G z)).comp
    (ContinuousMonoidHom.inl G (Aut (Cover.fiber H d z)))

theorem inertiaHom_apply (g : G) :
    inertiaHom B k hk G z g =
      presentationGroup B k hk G z
        (Cover.inertia (FiniteActions.test G H) (SingleObj.star G, d) z
          (FiniteActions.stabilizer G H d g)) :=
  product_inertia B k hk G z g

theorem arithmeticGroup_inertia (g : G) :
    arithmeticGroup B k hk G z L (g, 1) = inertiaHom B k hk G z g := by
  change productGroup B k hk G z (g, Cover.fieldGroup B k hk L z 1) = _
  rw [map_one]
  rfl

/-- The splitting given by the second factor at the trivial torsor. -/
def arithmeticSection : (L ≃ₐ[k] L) →ₜ* Aut (fiberAt B k hk G z) :=
  (ContinuousMonoidHom.ofClass (arithmeticGroup B k hk G z L)).comp
    (ContinuousMonoidHom.inr G (L ≃ₐ[k] L))

/-- The arithmetic sequence is split exact. The kernel is precisely inertia. -/
theorem arithmetic_exact :
    let i := inertiaHom B k hk G z
    let p := arithmeticProjection B k hk G z L
    Function.Injective i ∧ Function.Surjective p ∧
      p.toMonoidHom.ker = i.toMonoidHom.range ∧
      p.comp (arithmeticSection B k hk G z L) = ContinuousMonoidHom.id _ := by
  intro i p
  let e := arithmeticGroup B k hk G z L
  have hi : ∀ g, e (g, 1) = i g := arithmeticGroup_inertia B k hk G z L
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h he
    exact congrArg Prod.fst (e.injective ((hi g).trans (he.trans (hi h).symm)))
  · intro γ
    exact ⟨e (1, γ), arithmeticProjection_apply B k hk G z L 1 γ⟩
  · apply Subgroup.ext
    intro x
    constructor
    · obtain ⟨⟨g, γ⟩, rfl⟩ := e.surjective x
      intro h
      have hγ : γ = 1 := (arithmeticProjection_apply B k hk G z L g γ).symm.trans h
      exact ⟨g, (hi g).symm.trans (congrArg e (Prod.ext rfl hγ.symm))⟩
    · rintro ⟨g, rfl⟩
      exact (congrArg p (hi g).symm).trans (arithmeticProjection_apply B k hk G z L g 1)
  · apply ContinuousMonoidHom.ext
    exact arithmeticProjection_apply B k hk G z L 1

end Nyll.ModuliOfCurves.ClassifyingStack
