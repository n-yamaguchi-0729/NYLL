/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Small.ConstantStabilizer
public import Nyll.GaloisCohomology.HilbertianFields.Galois.FiniteExtension
import Nyll.GaloisCohomology.HilbertianFields.Diamond.Parameters

/-!
# Hilbert points over small Galois extensions

For a separable element over the enlarged field of constants,
one constant already determines its stabilizer. The finite-orbit
criterion then places the element in the rational function field
with that constant adjoined.
-/

@[expose] public section

namespace HilbertianFields

open Filter IntermediateField ProCGroups.FiniteGeneration

variable {I ι K : Type*} [Field K] {D : Ultrafilter I} {x : ι → Germ D.toFilter K}

/-- A Hilbert point remains a Hilbert point over any intermediate
extension of a Galois extension with small Galois group. The intermediate
extension need not be normal. -/
theorem IsHilbertPoint.subextension_of_small (hx : IsHilbertPoint K x)
    (E L : Type*) [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L] [IsGalois K L] (h : HasFiniteOpenSubgroupsOfIndex Gal(L/K)) :
    IsHilbertPoint E (germMap (E := E) D ∘ x) := by
  let f := germMap (K := K) (E := L) D
  let i := germMap (K := E) (E := L) D
  let S := Set.range (f ∘ x)
  let A := adjoin K S
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E L
  have he : i ∘ (germMap (K := K) (E := E) D ∘ x) = f ∘ x :=
    funext fun j ↦ germMap_tower (L := E) D (x j)
  apply isHilbertPoint_of_embedding i
  · rw [he]
    exact (hx.independent.map' f.injective).extendScalars E
  intro b hb
  rw [he] at hb ⊢
  have hy (j) : (1 : Gal(Germ D.toFilter L/K)) ((f ∘ x) j) ∈
      separableClosure A (Germ D.toFilter L) :=
    (separableClosure A (Germ D.toFilter L)).algebraMap_mem
      (⟨_, subset_adjoin K S (Set.mem_range_self j)⟩ : A)
  have hb' : IsSeparable A (i b) := Diamond.isSeparable_of_parameters A 1 hy hb
  obtain ⟨a, ha⟩ := exists_constant_stabilizer h b
    (finite_germAction_of_isIntegral (x := x) hb'.isIntegral)
  let z := algebraMap E (Germ D.toFilter L) a
  have hz : IsSeparable A z :=
    ((Algebra.IsSeparable.isSeparable K a).map (IsScalarTower.toAlgHom K E (Germ D.toFilter L))
      (IsScalarTower.toAlgHom K E (Germ D.toFilter L)).injective).tower_top A
  have hm := hx.mem_adjoin_of_fixed {z} (Set.finite_singleton _) (Set.forall_mem_singleton.mpr hz)
    hb' (fun σ hσ ↦ (ha σ).mp (hσ z rfl))
  change i b ∈ (adjoin A {z}).restrictScalars K at hm
  rw [adjoin_adjoin_left] at hm
  have hle : adjoin K (S ∪ {z}) ≤ (adjoin E S).restrictScalars K :=
    adjoin_le_iff.mpr (Set.union_subset (subset_adjoin E S)
      (Set.singleton_subset_iff.mpr ((adjoin E S).algebraMap_mem a)))
  exact hle hm

/-- A Hilbert point remains a Hilbert point over any Galois extension
whose Galois group has only finitely many open subgroups of each index.
See Fried–Jarden, Proposition 19.2.1. -/
theorem IsHilbertPoint.small_extension (hx : IsHilbertPoint K x)
    (L : Type*) [Field L] [Algebra K L] [IsGalois K L]
    (h : HasFiniteOpenSubgroupsOfIndex Gal(L/K)) :
    IsHilbertPoint L (germMap (E := L) D ∘ x) :=
  hx.subextension_of_small L L h

end HilbertianFields
