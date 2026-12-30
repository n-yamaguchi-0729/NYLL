/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Group
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.JannsenWingberg.Lifting.FiniteKernelCharacter

/-!
# Finite central pushouts of invariant kernel characters

The negative graph of an invariant kernel character is a normal subgroup of the product.
The quotient is a central extension of the original quotient by the coefficient group.
Applying the construction at the finite stage of a continuous kernel character gives the
finite central extension used in the cofinal character criterion.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg.FiniteCentralPushout

universe u v

variable {G : Type u} [Group G] {A : Type v} [CommGroup A]

/-- An invariant character of the specified normal subgroup. -/
structure InvariantCharacter (N : Subgroup G) [N.Normal] (A : Type v) [CommGroup A] where
  /-- The underlying group homomorphism. -/
  hom : N →* A
  /-- Each ambient conjugation preserves the character. -/
  conj_invariant : ∀ g : G, ∀ n : N, hom (MulAut.conjNormal g n) = hom n

variable {N : Subgroup G} [N.Normal] (b : InvariantCharacter N A)

/-- The subgroup formed by pairs of an inverse character value and its argument. -/
def relation : Subgroup (A × G) :=
  ({ toFun := fun n => ((b.hom n)⁻¹, (n : G))
     map_one' := by
       apply Prod.ext
       · change (b.hom (1 : N))⁻¹ = 1
         rw [map_one, inv_one]
       · rfl
     map_mul' := by
       intro x y
       apply Prod.ext
       · change (b.hom (x * y))⁻¹ = (b.hom x)⁻¹ * (b.hom y)⁻¹
         rw [map_mul, mul_inv_rev, mul_comm]
       · rfl } : N →* A × G).range

/-- The negative graph is normal by ambient conjugation invariance. -/
instance relation_normal : (relation b).Normal := by
  constructor
  rintro _ ⟨n, rfl⟩ ⟨a, g⟩
  refine ⟨MulAut.conjNormal g n, ?_⟩
  apply Prod.ext
  · change (b.hom (MulAut.conjNormal g n))⁻¹ = a * (b.hom n)⁻¹ * a⁻¹
    rw [b.conj_invariant, mul_comm a, mul_assoc, mul_inv_cancel, mul_one]
  · rfl

/-- The central pushout defined by quotienting by the negative graph. -/
abbrev Carrier := (A × G) ⧸ relation b

/-- The embedding of the central coefficient group. -/
def coefficient : A →* Carrier b :=
  (QuotientGroup.mk' (relation b)).comp (MonoidHom.inl A G)

/-- The canonical map from the original ambient group. -/
def ambient : G →* Carrier b :=
  (QuotientGroup.mk' (relation b)).comp (MonoidHom.inr A G)

/-- The map from the pushout to the quotient of the original ambient group. -/
def projection : Carrier b →* G ⧸ N :=
  QuotientGroup.lift (relation b) ((QuotientGroup.mk' N).comp (MonoidHom.snd A G)) (by
    rintro _ ⟨n, rfl⟩
    apply MonoidHom.mem_ker.mpr
    exact (QuotientGroup.eq_one_iff (N := N) n.val).2 n.property)

/-- The projection has the original quotient value on representatives. -/
@[simp] theorem projection_mk (a : A) (g : G) :
    projection b (QuotientGroup.mk' (relation b) (a, g)) = QuotientGroup.mk' N g :=
  rfl

/-- The projection is surjective. -/
theorem projection_surjective : Function.Surjective (projection b) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
  exact ⟨ambient b g, rfl⟩

/-- The coefficient embedding is injective. -/
theorem coefficient_injective : Function.Injective (coefficient b) := by
  apply (injective_iff_map_eq_one (coefficient b)).2
  intro a ha
  change QuotientGroup.mk' (relation b) (a, (1 : G)) = 1 at ha
  obtain ⟨n, hn⟩ := (QuotientGroup.eq_one_iff (N := relation b) _).mp ha
  have hn₁ : n = 1 := Subtype.ext (congrArg Prod.snd hn)
  have hn₂ := congrArg Prod.fst hn
  change (b.hom n)⁻¹ = a at hn₂
  rw [hn₁, map_one, inv_one] at hn₂
  exact hn₂.symm

/-- The image of the coefficient group is central. -/
theorem coefficient_commute (a : A) (x : Carrier b) : Commute (coefficient b a) x := by
  obtain ⟨⟨d, g⟩, rfl⟩ := QuotientGroup.mk'_surjective (relation b) x
  have h : Commute (a, (1 : G)) (d, g) := by
    change (a * d, 1 * g) = (d * a, g * 1)
    exact Prod.ext (mul_comm _ _) ((one_mul _).trans (mul_one _).symm)
  exact h.map (QuotientGroup.mk' (relation b))

/-- On the normal subgroup the ambient map is the original coefficient character. -/
@[simp] theorem ambient_subtype (n : N) :
    ambient b n.val = coefficient b (b.hom n) := by
  change QuotientGroup.mk' (relation b) ((1 : A), n.val) =
    QuotientGroup.mk' (relation b) (b.hom n, (1 : G))
  apply (QuotientGroup.eq_iff_div_mem (N := relation b)).2
  refine ⟨n, ?_⟩
  change ((b.hom n)⁻¹, n.val) = (1 / b.hom n, n.val / 1)
  rw [one_div, div_one]

/-- The projection has exactly the central coefficient subgroup as kernel. -/
theorem projection_ker_eq_range : (projection b).ker = (coefficient b).range := by
  ext x
  obtain ⟨⟨a, g⟩, rfl⟩ := QuotientGroup.mk'_surjective (relation b) x
  constructor
  · intro hx
    have hg : g ∈ N := (QuotientGroup.eq_one_iff (N := N) _).1
      (MonoidHom.mem_ker.mp hx)
    let n : N := ⟨g, hg⟩
    refine ⟨a * b.hom n, ?_⟩
    rw [map_mul, ← ambient_subtype b n]
    change QuotientGroup.mk' (relation b) (a, (1 : G)) *
      QuotientGroup.mk' (relation b) ((1 : A), g) = _
    rw [← map_mul]
    exact congrArg (QuotientGroup.mk' (relation b))
      (Prod.ext (mul_one a) (one_mul g))
  · rintro ⟨c, hc⟩
    apply MonoidHom.mem_ker.mpr
    rw [← hc]
    rfl

/-- Finite ambient and coefficient groups give a finite central pushout. -/
instance carrier_finite [Finite G] [Finite A] : Finite (Carrier b) :=
  Finite.of_surjective (QuotientGroup.mk' (relation b)) (QuotientGroup.mk'_surjective _)

section FiniteStage

open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [TopologicalSpace A]

variable {R : ClosedSubgroup H} [R.Normal] {U : OpenNormalSubgroup H}
  (c : InvariantCharacter (quotientImage (R : Subgroup H) U) A)

/-- The map from the original ambient group to the finite central pushout. -/
def ambientMap : H →ₜ* Carrier c where
  toMonoidHom := (ambient c).comp (quotientProj U).toMonoidHom
  continuous_toFun := (show Continuous (ambient c : (H ⧸ (U : Subgroup H)) → Carrier c) from
    continuous_of_discreteTopology).comp (quotientProj U).continuous_toFun

/-- On the original kernel the pushout map takes precisely the original character values. -/
theorem ambientMap_subtype {χ : R →ₜ* A}
    (h : c.hom.comp (quotientImageHom (R : Subgroup H) U) = χ.toMonoidHom) (r : R) :
    ambientMap c r.val = coefficient c (χ r) :=
  (ambient_subtype c (quotientImageHom (R : Subgroup H) U r)).trans
    (congrArg (coefficient c) (DFunLike.congr_fun h r))

/-- The actual finite quotient map on the quotient by the original kernel. -/
def baseMap (R : ClosedSubgroup H) [R.Normal] (U : OpenNormalSubgroup H) :
    H ⧸ (R : Subgroup H) →ₜ*
      (H ⧸ (U : Subgroup H)) ⧸ quotientImage (R : Subgroup H) U := by
  let q : (H ⧸ (U : Subgroup H)) →ₜ* _ :=
    { toMonoidHom := QuotientGroup.mk' (quotientImage (R : Subgroup H) U)
      continuous_toFun := QuotientGroup.continuous_mk }
  refine ProCGroups.QuotientGroup.liftₜ (R : Subgroup H) (q.comp (quotientProj U)) ?_
  intro r hr
  apply MonoidHom.mem_ker.mpr
  exact (QuotientGroup.eq_one_iff _).2 ⟨r, hr, rfl⟩

/-- The pushout projection and the original kernel quotient give the same finite value. -/
theorem projection_ambientMap (g : H) :
    projection c (ambientMap c g) = baseMap R U (QuotientGroup.mk' (R : Subgroup H) g) :=
  rfl

/-- A lift of the original base map through the finite central extension extends the original
kernel character to the ambient group. -/
theorem exists_extension_of_lift [DiscreteTopology A] {χ : R →ₜ* A}
    (hχ : c.hom.comp (quotientImageHom (R : Subgroup H) U) = χ.toMonoidHom)
    (s : (H ⧸ (R : Subgroup H)) →ₜ* Carrier c)
    (hs : ∀ x, projection c (s x) = baseMap R U x) :
    ∃ η : H →ₜ* A, ∀ r : R, η r.val = χ r := by
  have : DiscreteTopology (Carrier c) := QuotientGroup.discreteTopology (isOpen_discrete _)
  let q : H →ₜ* H ⧸ (R : Subgroup H) :=
    { toMonoidHom := QuotientGroup.mk' (R : Subgroup H)
      continuous_toFun := QuotientGroup.continuous_mk }
  let r := s.comp q
  let δ : H → Carrier c := fun g => ambientMap c g * (r g)⁻¹
  have hδ (g : H) : δ g ∈ (coefficient c).range := by
    rw [← projection_ker_eq_range]
    apply MonoidHom.mem_ker.mpr
    change projection c (ambientMap c g * (r g)⁻¹) = 1
    rw [map_mul, map_inv, projection_ambientMap]
    change baseMap R U (q g) * (projection c (s (q g)))⁻¹ = 1
    rw [hs, mul_inv_cancel]
  let value : H → A := fun g => Function.invFun (coefficient c) (δ g)
  have hValue (g : H) : coefficient c (value g) = δ g := Function.invFun_eq (hδ g)
  have hAmbient (g : H) : ambientMap c g = coefficient c (value g) * r g := by
    rw [hValue]
    change ambientMap c g = ambientMap c g * (r g)⁻¹ * r g
    rw [inv_mul_cancel_right]
  let η : H →ₜ* A :=
    { toFun := value
      map_one' := by
        apply coefficient_injective c
        rw [hValue, map_one]
        change ambientMap c 1 * (r 1)⁻¹ = 1
        rw [map_one, map_one, inv_one, one_mul]
      map_mul' := by
        intro g k
        apply coefficient_injective c
        rw [map_mul, hValue]
        change ambientMap c (g * k) * (r (g * k))⁻¹ =
          coefficient c (value g) * coefficient c (value k)
        rw [map_mul, map_mul, hAmbient g, hAmbient k]
        calc
          _ = coefficient c (value g) *
              (r g * coefficient c (value k)) * (r g)⁻¹ := by group
          _ = _ := by
            rw [← (coefficient_commute c (value k) (r g)).eq]
            group
      continuous_toFun :=
        (show Continuous (Function.invFun (coefficient c)) from continuous_of_discreteTopology).comp
          ((ambientMap c).continuous_toFun.mul r.continuous_toFun.inv) }
  refine ⟨η, fun n => coefficient_injective c ?_⟩
  change coefficient c (value n.val) = coefficient c (χ n)
  rw [hValue]
  have hqn : q n.val = 1 := (QuotientGroup.eq_one_iff _).2 n.property
  change ambientMap c n.val * (s (q n.val))⁻¹ = coefficient c (χ n)
  rw [hqn, map_one, inv_one, mul_one, ambientMap_subtype c hχ]

/-- An invariant continuous kernel character supplies the finite-stage pushout coefficient data. -/
theorem exists_finite_stage [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [DiscreteTopology A] (R : ClosedSubgroup H) [R.Normal] (χ : R →ₜ* A)
    (hχ : ∀ g : H, ∀ r : R, χ (MulAut.conjNormal g r) = χ r) :
    ∃ U : OpenNormalSubgroup H, ∃ c : InvariantCharacter (quotientImage (R : Subgroup H) U) A,
      c.hom.comp (quotientImageHom (R : Subgroup H) U) = χ.toMonoidHom := by
  obtain ⟨U, ψ, hψ, hInv⟩ := exists_invariant_character_on_finite_image R χ hχ
  exact ⟨U, ⟨ψ, hInv⟩, hψ⟩

end FiniteStage

end JannsenWingberg.FiniteCentralPushout

end
