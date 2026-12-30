/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Subrepresentation
import Nyll.JannsenWingberg.FiniteAlgebra.FiniteRepresentationCancellation
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # The regular complement of a marked plane -/

public section

namespace Representation

open scoped MonoidAlgebra

universe u v w

/-- The marked trivial and scalar generators split off with their evaluation
coordinates and the original pairing on the orthogonal complement. -/
theorem exists_markedPlaneProdEquiv {k : Type u} {G : Type v} {H : Type w}
    [CommRing k] [Group G] [AddCommGroup H] [Module k H]
    (ρ : Representation k G H) (η : Representation k G k)
    (χ : G → kˣ) (hη : ∀ g z, η g z = (χ g : k) * z)
    (b : H →ₗ[k] H →ₗ[k] k) (ν w : H) (ha : ∀ x, b x x = 0) (hων : b w ν = 1)
    (hν : ∀ g, ρ g ν = ν) (hw : ∀ g, ρ g w = (χ g : k) • w)
    (S : Subrepresentation ρ) (hS : S.toSubmodule = (b w).ker ⊓ (b.flip ν).ker) :
    ∃ e : (((trivial k G k).prod η).prod S.toRepresentation).Equiv ρ,
      (∀ x, e x = x.1.1 • ν + x.1.2 • w + x.2.val) ∧
      ∀ x y, b (e x) (e y) =
        x.1.2 * y.1.1 - x.1.1 * y.1.2 + b x.2.val y.2.val := by
  let ℓ := b w
  let m := b.flip ν
  let A := S.toSubmodule
  have hZero (x : A) : ℓ x = 0 ∧ m x = 0 := by
    have hx : x.val ∈ (b w).ker ⊓ (b.flip ν).ker := hS ▸ x.property
    exact hx
  let plane := (trivial k G k).prod η
  let fw : k →ₗ[k] H := (LinearMap.id : k →ₗ[k] k).smulRight w
  let fν : k →ₗ[k] H := (LinearMap.id : k →ₗ[k] k).smulRight ν
  let f := (fν.coprod fw).coprod A.subtype
  have hfl (z : (k × k) × A) : ℓ (f z) = z.1.1 := by
    have hz : ℓ z.2 = 0 := (hZero z.2).1
    change b w (z.1.1 • ν + z.1.2 • w + z.2) = z.1.1
    rw [map_add, map_add, map_smul, map_smul, hων, ha w, hz]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
  have hfm (z : (k × k) × A) : m (f z) = z.1.2 := by
    have hz : m z.2 = 0 := (hZero z.2).2
    change m (z.1.1 • ν + z.1.2 • w + z.2) = z.1.2
    rw [map_add, map_add, map_smul, map_smul, show m ν = 0 from ha ν, show m w = 1 from hων, hz]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have hf : Function.Bijective f := by
    constructor
    · intro z z' h
      have h1 : z.1.1 = z'.1.1 := (hfl z).symm.trans ((congrArg ℓ h).trans (hfl z'))
      have h2 : z.1.2 = z'.1.2 := (hfm z).symm.trans ((congrArg m h).trans (hfm z'))
      have hBoth : z.1 = z'.1 := Prod.ext h1 h2
      apply Prod.ext hBoth
      apply Subtype.ext
      change z.1.1 • ν + z.1.2 • w + z.2.val = z'.1.1 • ν + z'.1.2 • w + z'.2.val at h
      rw [h1, h2] at h
      exact add_left_cancel h
    · intro x
      let a := x - ℓ x • ν - m x • w
      have ha' : a ∈ A := by
        change a ∈ S.toSubmodule
        rw [hS]
        constructor
        · change ℓ (x - ℓ x • ν - m x • w) = 0
          simp only [map_sub, map_smul, show ℓ ν = 1 from hων, show ℓ w = 0 from ha w,
            smul_eq_mul, mul_one, mul_zero, sub_self]
        · change m (x - ℓ x • ν - m x • w) = 0
          simp only [map_sub, map_smul, show m ν = 0 from ha ν, show m w = 1 from hων,
            smul_eq_mul, mul_one, mul_zero, sub_self, sub_zero]
      refine ⟨((ℓ x, m x), ⟨a, ha'⟩), ?_⟩
      change ℓ x • ν + m x • w + (x - ℓ x • ν - m x • w) = x
      abel
  let ePlane : (plane.prod S.toRepresentation).Equiv ρ :=
    Representation.Equiv.mk (LinearEquiv.ofBijective f hf) fun g => LinearMap.ext fun z => by
      change z.1.1 • ν + (η g z.1.2) • w + ρ g z.2.val =
        ρ g (z.1.1 • ν + z.1.2 • w + z.2.val)
      rw [map_add, map_add, map_smul, map_smul, hν g, hw g, hη, smul_smul, mul_comm (χ g : k)]
  refine ⟨ePlane, fun _ => rfl, fun x y => ?_⟩
  have hAlt : (b : LinearMap.BilinForm k H).IsAlt := ha
  have hνw : b ν w = -1 :=
    (LinearMap.BilinForm.IsAlt.neg_eq hAlt w ν).symm.trans (congrArg Neg.neg hων)
  have hwx : b w x.2.val = 0 := (hZero x.2).1
  have hwy : b w y.2.val = 0 := (hZero y.2).1
  have hxν : b x.2.val ν = 0 := (hZero x.2).2
  have hyν : b y.2.val ν = 0 := (hZero y.2).2
  have hxw : b x.2.val w = 0 :=
    (LinearMap.BilinForm.IsAlt.neg_eq hAlt w x.2.val).symm.trans (by rw [hwx, neg_zero])
  have hνy : b ν y.2.val = 0 :=
    (LinearMap.BilinForm.IsAlt.neg_eq hAlt y.2.val ν).symm.trans (by rw [hyν, neg_zero])
  change b (x.1.1 • ν + x.1.2 • w + x.2.val) (y.1.1 • ν + y.1.2 • w + y.2.val) = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hνw, hων,
    hwy, hxν, hxw, hνy, ha ν, ha w, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
  ring

/-- The finite representation remaining after the trivial and scalar lines is
the orthogonal complement of the marked plane. This includes any finite number
of regular summands, with the original restricted action. -/
theorem exists_regular_orthogonalComplement {k : Type u} {G : Type v} {H V : Type w}
    [Field k] [Group G]
    [AddCommGroup H] [Module k H] [Finite k] [Finite H]
    [AddCommGroup V] [Module k V] [Finite V] {σ : Representation k G V}
    (ρ : Representation k G H) (η : Representation k G k)
    (χ : G → kˣ) (hη : ∀ g z, η g z = (χ g : k) * z)
    (e : ρ.Equiv ((trivial k G k).prod (σ.prod η)))
    (b : H →ₗ[k] H →ₗ[k] k) (ν w : H) (ha : ∀ x, b x x = 0) (hων : b w ν = 1)
    (hν : ∀ g, ρ g ν = ν) (hw : ∀ g, ρ g w = (χ g : k) • w)
    (hB : ∀ g x y, b (ρ g x) (ρ g y) = (χ g : k) * b x y) :
    ∃ S : Subrepresentation ρ, S.toSubmodule = (b w).ker ⊓ (b.flip ν).ker ∧
      Nonempty (S.toRepresentation.Equiv σ) := by
  let ℓ := b w
  let m := b.flip ν
  let A := ℓ.ker ⊓ m.ker
  have hA (g : G) (x : H) (hx : x ∈ A) : ρ g x ∈ A := by
    have hl : b w x = 0 := hx.1
    have hm : b x ν = 0 := hx.2
    have hl' := hB g w x
    rw [hw g, map_smul, LinearMap.smul_apply, hl, mul_zero, smul_eq_mul] at hl'
    have hm' := hB g x ν
    rw [hν g, hm, mul_zero] at hm'
    exact ⟨(mul_eq_zero.mp hl').resolve_left (Units.ne_zero _), hm'⟩
  let S : Subrepresentation ρ := ⟨A, hA⟩
  obtain ⟨ePlane, _, _⟩ := exists_markedPlaneProdEquiv ρ η χ hη b ν w ha hων hν hw S rfl
  let plane := (trivial k G k).prod η
  let reg := σ
  let perm : ((trivial k G k).prod (reg.prod η)).Equiv (plane.prod reg) :=
    Representation.Equiv.mk
      (((LinearEquiv.refl k k).prodCongr (LinearEquiv.prodComm k V k)).trans
        (LinearEquiv.prodAssoc k k k V).symm) fun g => LinearMap.ext fun x => rfl
  let : Finite S.toSubmodule := Finite.of_injective Subtype.val Subtype.coe_injective
  refine ⟨S, rfl, ?_⟩
  exact nonempty_equiv_of_prod_left ((ePlane.trans e).trans perm)

end Representation
