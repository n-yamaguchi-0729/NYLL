/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Restriction
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Relative normalized cochains

The kernel of restriction is realized degreewise as the subgroup of
normalized cochains vanishing on the subcomplex. Its inclusion and the
restriction map form a short exact sequence of cochain complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

variable {A X : SSet.{u}} (L : LocalSystem X Ab.{u}) (i : A ⟶ X) {n : ℕ}

/-- Normalized local cochains which vanish on the specified subcomplex. -/
def relativeGroup (n : ℕ) : AddSubgroup (L.normalizedCochains.X n) :=
  ((L.restrictNormalized i).f n).hom.ker

theorem mem_relativeGroup_iff (v : L.normalizedCochains.X n) :
    v ∈ L.relativeGroup i n ↔ ∀ x : A _⦋n⦌, L.normalizedEval (i.app _ x) v = 0 :=
  L.restrictNormalized_eq_zero_iff i v

/-- The differential restricts to cochains of the pair. -/
theorem d_mem_relativeGroup (m : ℕ) {v : L.normalizedCochains.X n}
    (h : v ∈ L.relativeGroup i n) :
    L.normalizedCochains.d n m v ∈ L.relativeGroup i m :=
  (ConcreteCategory.congr_hom ((L.restrictNormalized i).comm n m) v).symm.trans
    ((congrArg ((L.pullback i).normalizedCochains.d n m) h).trans (map_zero _))

/-- The kernel complex of restriction to a subcomplex. -/
def relativeCochains : CochainComplex Ab.{u} ℕ where
  X n := AddCommGrpCat.of (L.relativeGroup i n)
  d n m := AddCommGrpCat.ofHom
    (((L.normalizedCochains.d n m).hom.comp (L.relativeGroup i n).subtype).codRestrict
      (L.relativeGroup i m) fun v ↦ L.d_mem_relativeGroup i m v.property)
  shape i j h := ConcreteCategory.hom_ext _ _ fun v ↦
    Subtype.ext (ConcreteCategory.congr_hom (L.normalizedCochains.shape i j h) v.val)
  d_comp_d' i j k _ _ := ConcreteCategory.hom_ext _ _ fun v ↦
    Subtype.ext (ConcreteCategory.congr_hom (L.normalizedCochains.d_comp_d i j k) v.val)

/-- Inclusion of relative cochains in normalized cochains on the ambient space. -/
def relativeι : L.relativeCochains i ⟶ L.normalizedCochains where
  f n := AddCommGrpCat.ofHom (L.relativeGroup i n).subtype
  comm' _ _ _ := rfl

/-- Relative, absolute, and subcomplex cochains, in that order. -/
def relativeSequence : ShortComplex (CochainComplex Ab.{u} ℕ) :=
  ShortComplex.mk (L.relativeι i) (L.restrictNormalized i) (by
    apply HomologicalComplex.Hom.ext
    funext i
    exact ConcreteCategory.hom_ext _ _ fun v ↦ v.property)

theorem relativeSequence_shortExact [Mono i] : (L.relativeSequence i).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro k
  refine {
    exact := (ShortComplex.ab_exact_iff _).mpr ?_
    mono_f := (AddCommGrpCat.mono_iff_injective _).mpr ?_
    epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr (L.restrictNormalized_surjective i k) }
  · exact fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
  · exact fun _ _ h ↦ Subtype.ext h

/-- Relative simplicial cohomology with local coefficients. -/
def relativeCohomology (n : ℕ) : Ab.{u} := (L.relativeCochains i).homology n

end EtaleHomotopy.LocalSystem
