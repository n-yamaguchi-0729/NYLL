/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Abelian.Coordinates
public import Nyll.GaloisCohomology.HilbertianFields.Galois.GermAction

/-!
# Affine parameters in an ultrapower
-/

@[expose] public section

namespace HilbertianFields.Abelian

open Filter IntermediateField

variable {K Ω I ι : Type*} [Field K] [Field Ω] [Algebra K Ω]
  {D : Ultrafilter I}

/-- A linear combination over separable constants is separable over the
field of the original coordinates. -/
theorem affineValue_mem_separableClosure {E : Type*} [Field E] [Algebra K E]
    [Algebra Ω E] [IsScalarTower K Ω E] (x : ι ⊕ ι → E) {m : Ω}
    (hm : IsSeparable K m) (i : ι) :
    affineValue x m i ∈ separableClosure (adjoin K (Set.range x)) E := by
  let A := adjoin K (Set.range x)
  let S := separableClosure A E
  have hc : algebraMap Ω E m ∈ S := mem_separableClosure_iff.mpr
    ((hm.map (IsScalarTower.toAlgHom K Ω E) (IsScalarTower.toAlgHom K Ω E).injective).tower_top A)
  have hx (j) : x j ∈ S := S.algebraMap_mem (⟨_, subset_adjoin K _ (Set.mem_range_self j)⟩ : A)
  exact S.add_mem (hx _) (S.mul_mem hc (hx _))

/-- A constant Galois automorphism acts on an affine parameter by changing
only its slope. -/
theorem germAction_affineValue (x : ι ⊕ ι → Germ D.toFilter K) (m : Ω) (u : Gal(Ω/K)) (i : ι) :
    germAction D (fun _ ↦ u) (affineValue (germMap D ∘ x) m i) =
      affineValue (germMap D ∘ x) (u m) i := by
  simp only [affineValue, Function.comp_apply, map_add, map_mul, germAction_constant,
    germAction_germMap]

/-- Evaluating the linear polynomials at the coordinates before forming
germs gives the same tuple as evaluating them in the ultrapower. -/
theorem germTuple_affineValue (D : Ultrafilter I) (x : I → ι ⊕ ι → K) (m : Ω) :
    germTuple D (fun j ↦ affineValue (algebraMap K Ω ∘ x j) m) =
      affineValue (germMap (E := Ω) D ∘ germTuple D x) m := by
  funext i
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun _ ↦ rfl

end HilbertianFields.Abelian
