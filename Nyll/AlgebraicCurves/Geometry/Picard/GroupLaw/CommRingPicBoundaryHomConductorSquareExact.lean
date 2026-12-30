/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.Ring.RingNF

/-! # The boundary map for a conductor square

For an invertible submodule of the larger ring, reduction of the module
embeds in the residue ring. It is free of rank one exactly when its image
is generated over the smaller residue ring by a single unit. This is the
criterion used to compute the image of the boundary map.
-/

@[expose] public section

noncomputable section

universe u v

open TensorProduct

namespace CommRing.Pic.Conductor

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [Algebra A B]
  (I : Ideal B)

local notation "ι" => algebraMap A B
local notation "J" => I.comap ι
local notation "q" => Ideal.Quotient.mk I
local notation "p" => Ideal.Quotient.mk J
local notation "j" => Ideal.quotientMap I ι le_rfl

/-- The inverse image of a translate of the smaller residue ring. -/
private def patch (u : (B ⧸ I)ˣ) : Submodule A B where
  carrier := {x | ∃ a : A ⧸ J, j a = u.val * q x}
  zero_mem' := ⟨0, by rw [map_zero, map_zero, mul_zero]⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, map_add, mul_add]⟩
  smul_mem' := by
    rintro r x ⟨a, ha⟩
    exact ⟨p r * a, by rw [map_mul, Ideal.quotientMap_mk, ha, Algebra.smul_def,
      map_mul, mul_left_comm]⟩

private theorem residue (u : (B ⧸ I)ˣ) {x : B} :
    x ∈ patch (A := A) I u ↔ ∃ a : A, u.val * q x = q (ι a) := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨a, hr.symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨p a, ha.symm⟩

private theorem liftMember (u : (B ⧸ I)ˣ) :
    ∃ x ∈ patch (A := A) I u, q x = (u⁻¹).val := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u⁻¹).val
  exact ⟨x, ⟨1, by rw [hx, Units.mul_inv, map_one]⟩, hx⟩

private theorem contains (u : (B ⧸ I)ˣ) {x : B} (hx : x ∈ I) : x ∈ patch (A := A) I u :=
  ⟨0, by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero, mul_zero]⟩

private theorem patch_mul (u v : (B ⧸ I)ˣ) :
    patch (A := A) I (u * v) = patch I u * patch I v := by
  obtain ⟨x, hx, ex⟩ := liftMember (A := A) I u
  obtain ⟨y, hy, ey⟩ := liftMember (A := A) I v
  -- Divide by a lift of one residue unit, correcting the error inside I.
  obtain ⟨z, ez⟩ := Ideal.Quotient.mk_surjective v.val
  have error : 1 - z * y ∈ I := by
    rw [← Ideal.Quotient.eq, map_one, map_mul, ez, ey, Units.mul_inv]
  have absorb {r : B} (hr : r ∈ I) : r ∈ patch (A := A) I u * patch I v := by
    have eq : r * z * y + r * (1 - z * y) = r := by ring
    exact eq ▸ add_mem (Submodule.mul_mem_mul (contains I u (I.mul_mem_right _ hr)) hy)
      (Submodule.mul_mem_mul (contains I u hr) (contains I v error))
  apply le_antisymm
  · intro r hr
    obtain ⟨a, ha⟩ := (residue I _).mp hr
    have diff : r - a • (x * y) ∈ I := by
      rw [← Ideal.Quotient.eq, Algebra.smul_def, map_mul, map_mul, ex, ey, ← ha,
        Units.val_mul]
      calc
        q r = ((u.val * (u⁻¹).val) * (v.val * (v⁻¹).val)) * q r := by
          rw [Units.mul_inv, Units.mul_inv, one_mul, one_mul]
        _ = _ := by ring
    exact (sub_add_cancel r (a • (x * y))) ▸
      add_mem (absorb diff) ((patch (A := A) I u * patch I v).smul_mem a
        (Submodule.mul_mem_mul hx hy))
  · apply Submodule.mul_le.mpr
    rintro a ⟨r, hr⟩ b ⟨s, hs⟩
    exact ⟨r * s, by rw [map_mul, hr, hs, Units.val_mul, map_mul, mul_mul_mul_comm]⟩

variable {I} (conductor : ∀ b ∈ I, b ∈ Set.range (algebraMap A B))

include conductor in
private theorem liftBase {x : B} {r : A ⧸ J} (eq : q x = j r) : x ∈ Set.range ι := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at eq
  obtain ⟨b, hb⟩ := conductor _ eq
  exact ⟨b + a, by rw [map_add, hb, sub_add_cancel]⟩

include conductor in
private theorem patch_one : patch (A := A) I 1 = 1 := by
  ext x
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨r, hr⟩
    exact liftBase conductor (r := r) (by simpa only [Units.val_one, one_mul] using hr.symm)
  · rintro ⟨a, rfl⟩
    exact ⟨p a, by rw [Units.val_one, one_mul, Ideal.quotientMap_mk]⟩

private def line (u : (B ⧸ I)ˣ) : (Submodule A B)ˣ :=
  ⟨patch I u, patch I u⁻¹, by rw [← patch_mul, mul_inv_cancel, patch_one conductor],
    by rw [← patch_mul, inv_mul_cancel, patch_one conductor]⟩

private def lines : (B ⧸ I)ˣ →* (Submodule A B)ˣ where
  toFun := line conductor
  map_one' := Units.ext (patch_one conductor)
  map_mul' u v := Units.ext (patch_mul I u v)

/-- A submodule unit generates the whole ring after extension. -/
private theorem generates (U : (Submodule A B)ˣ) :
    (1 : B) ∈ (⊤ : Submodule A B) * U.val := by
  have h : (U⁻¹).val * U.val ≤ (⊤ : Submodule A B) * U.val :=
    Submodule.mul_le.mpr fun _ _ _ hx => Submodule.mul_mem_mul Submodule.mem_top hx
  rw [Units.inv_mul, Submodule.one_le] at h
  exact h

include conductor in
private theorem kills (U : (Submodule A B)ˣ) {x : B} (hx : x ∈ I) :
    ∃ m : ↥U.val, m ∈ J • (⊤ : Submodule A ↥U.val) ∧ m.val = x := by
  have aux (r : B) (hr : r ∈ (⊤ : Submodule A B) * U.val) :
      ∃ m : ↥U.val, m ∈ J • (⊤ : Submodule A ↥U.val) ∧ m.val = x * r := by
    refine Submodule.mul_induction_on hr (fun a _ b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨c, hc⟩ := conductor _ (I.mul_mem_right a hx)
      have h : c ∈ J := Ideal.mem_comap.mpr (hc.symm ▸ I.mul_mem_right a hx)
      exact ⟨c • (⟨b, hb⟩ : ↥U.val), Submodule.smul_mem_smul h Submodule.mem_top,
        by rw [Submodule.coe_smul, Algebra.smul_def, hc, mul_assoc]⟩
    · obtain ⟨m, hm, e⟩ := ha
      obtain ⟨n, hn, f⟩ := hb
      exact ⟨m + n, add_mem hm hn, by rw [Submodule.coe_add, e, f, mul_add]⟩
  simpa only [mul_one] using aux 1 (generates U)

include conductor in
private theorem reduced_eq (U : (Submodule A B)ˣ) (x y : ↥U.val) :
    (1 : A ⧸ J) ⊗ₜ[A] x = (1 : A ⧸ J) ⊗ₜ[A] y ↔ q x.val = q y.val := by
  rw [← (quotTensorEquivQuotSMul (↥U.val) J).injective.eq_iff,
    quotTensorEquivQuotSMul_mk_one_tmul, quotTensorEquivQuotSMul_mk_one_tmul,
    Submodule.Quotient.eq, Ideal.Quotient.eq]
  change (x - y) ∈ J • (⊤ : Submodule A ↥U.val) ↔ (x - y).val ∈ I
  generalize x - y = m
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm (fun a ha b _ => ?_) (fun _ _ h k => add_mem h k)
    rw [Submodule.coe_smul, Algebra.smul_def]
    exact I.mul_mem_right _ (Ideal.mem_comap.mp ha)
  · intro hm
    obtain ⟨n, hn, eq⟩ := kills conductor U hm
    exact (Subtype.ext eq : n = m) ▸ hn

private theorem representative (U : (Submodule A B)ˣ) (z : (A ⧸ J) ⊗[A] ↥U.val) :
    ∃ m : ↥U.val, 1 ⊗ₜ[A] m = z := by
  let e := quotTensorEquivQuotSMul (↥U.val) J
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (e z)
  refine ⟨m, e.injective ?_⟩
  unfold e
  rw [quotTensorEquivQuotSMul_mk_one_tmul]
  exact hm

include conductor in
private theorem compareMultiples (U : (Submodule A B)ˣ) (x y : ↥U.val) (a b : A) :
    p a • ((1 : A ⧸ J) ⊗ₜ[A] x) = p b • ((1 : A ⧸ J) ⊗ₜ[A] y) ↔
      q (ι a) * q x.val = q (ι b) * q y.val := by
  have h (r : A) (m : ↥U.val) :
      p r • ((1 : A ⧸ J) ⊗ₜ[A] m) = (1 : A ⧸ J) ⊗ₜ[A] (r • m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      ← (quotTensorEquivQuotSMul (↥U.val) J).injective.eq_iff,
      quotTensorEquivQuotSMul_mk_tmul, quotTensorEquivQuotSMul_mk_one_tmul]
  rw [h, h, reduced_eq conductor U, Submodule.coe_smul, Submodule.coe_smul,
    Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]

variable [FaithfulSMul A B]

include conductor in
private theorem trivialReduction (U : (Submodule A B)ˣ) :
    mapAlgebra A (A ⧸ J) (Submodule.unitsToPic A B U) = 1 ↔
      ∃ u, U = line (A := A) conductor u := by
  let e := LinearEquiv.baseChange A (A ⧸ J) _ _ (Submodule.unitsToPicEquiv U)
  rw [mapAlgebra_apply, mk_eq_one_iff]
  constructor
  · rintro ⟨i⟩
    let l := i.symm ≪≫ₗ e
    obtain ⟨m, hm⟩ := representative (I := I) U (l 1)
    have coord {x : B} (hx : x ∈ U.val) : ∃ a : A, q x = q (ι a) * q m.val := by
      let y : ↥U.val := ⟨x, hx⟩
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (l.symm (1 ⊗ₜ[A] y))
      refine ⟨a, ?_⟩
      have same : p a • ((1 : A ⧸ J) ⊗ₜ[A] m) = p 1 • ((1 : A ⧸ J) ⊗ₜ[A] y) := by
        rw [hm, ← map_smul, smul_eq_mul, mul_one, ha, LinearEquiv.apply_symm_apply,
          map_one, one_smul]
      have rel := (compareMultiples conductor U m y a 1).mp same
      rw [map_one, map_one, one_mul] at rel
      exact rel.symm
    have unit : IsUnit (q m.val) := by
      have divides (r : B) (hr : r ∈ (⊤ : Submodule A B) * U.val) : q m.val ∣ q r := by
        refine Submodule.mul_induction_on hr (fun a _ b hb => ?_) (fun x y hx hy => ?_)
        · obtain ⟨w, hw⟩ := coord hb
          rw [map_mul, hw]
          exact ⟨q a * q (ι w), by ring⟩
        · rw [map_add]
          exact dvd_add hx hy
      exact isUnit_of_dvd_one (by simpa only [map_one] using divides 1 (generates U))
    refine ⟨unit.unit⁻¹, Units.ext ?_⟩
    change U.val = patch I unit.unit⁻¹
    ext x
    rw [residue]
    simp only [Units.inv_mul_eq_iff_eq_mul, IsUnit.unit_spec, mul_comm (q m.val)]
    refine ⟨coord, ?_⟩
    rintro ⟨a, ha⟩
    rw [← map_mul, Ideal.Quotient.eq] at ha
    obtain ⟨n, _, hn⟩ := kills conductor U ha
    have eq : n.val + a • m.val = x := by rw [hn, Algebra.smul_def, sub_add_cancel]
    exact eq ▸ add_mem n.property (U.val.smul_mem a m.property)
  · rintro ⟨u, rfl⟩
    obtain ⟨x, hx, ex⟩ := liftMember (A := A) I u
    let V := (line (A := A) conductor u).val
    let m : ↥V := ⟨x, hx⟩
    let basis := LinearMap.toSpanSingleton (A ⧸ J) ((A ⧸ J) ⊗[A] ↥V) (1 ⊗ₜ[A] m)
    have bij : Function.Bijective basis := by
      constructor
      · intro a b eq
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
        have same := (compareMultiples conductor (line (A := A) conductor u) m m r s).mp eq
        rw [show q m.val = (u⁻¹).val from ex] at same
        apply Ideal.quotientMap_injective (I := I) (f := ι)
        rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk]
        simpa only [mul_assoc, Units.inv_mul, mul_one] using congrArg (· * u.val) same
      · intro z
        obtain ⟨y, rfl⟩ := representative (I := I) (line (A := A) conductor u) z
        obtain ⟨a, ha⟩ := (residue (A := A) I u).mp y.property
        have rel := (compareMultiples conductor (line (A := A) conductor u) m y a 1).mpr (by
          rw [← ha, show q m.val = (u⁻¹).val from ex, mul_right_comm, Units.mul_inv,
            map_one, map_one])
        rw [map_one, one_smul] at rel
        exact ⟨p a, rel⟩
    exact ⟨e ≪≫ₗ (LinearEquiv.ofBijective basis bij).symm⟩

private theorem liftPair {C D : Type*} [CommRing C] [CommRing D] (f : C →+* D)
    (inj : Function.Injective f) (u : Dˣ) (hx : u.val ∈ Set.range f)
    (hy : (u⁻¹).val ∈ Set.range f) : ∃ a : Cˣ, f a.val = u.val := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  have eq : x * y = 1 := inj (by rw [map_mul, hx, hy, Units.mul_inv, map_one])
  exact ⟨⟨x, y, eq, (mul_comm _ _).trans eq⟩, hx⟩

include conductor in
private theorem kernel (u : (B ⧸ I)ˣ) :
    Submodule.unitsToPic A B (line (A := A) conductor u) = 1 ↔
      ∃ (t : Bˣ) (a : (A ⧸ J)ˣ), u.val = j a.val * q t.val := by
  rw [← MonoidHom.mem_ker, Submodule.ker_unitsToPic]
  constructor
  · rintro ⟨t, ht⟩
    have member (s : Bˣ) (v : (B ⧸ I)ˣ)
        (eq : Submodule.span A {s.val} = patch I v) :
        v.val * q s.val ∈ Set.range j := by
      have mem : s.val ∈ patch (A := A) I v := eq ▸ Submodule.mem_span_singleton_self _
      exact mem
    let v := u * Units.map (q).toMonoidHom t
    have x : v.val ∈ Set.range j := member t u (congrArg Units.val ht)
    have y : (v⁻¹).val ∈ Set.range j := by
      unfold v
      rw [mul_inv, ← map_inv]
      exact member t⁻¹ u⁻¹ (congrArg (fun r : (Submodule A B)ˣ => (r⁻¹).val) ht)
    obtain ⟨a, ha⟩ := liftPair j (Ideal.quotientMap_injective (I := I) (f := ι)) v x y
    refine ⟨t⁻¹, a, ?_⟩
    rw [ha]
    change u.val = u.val * q t.val * q (t⁻¹).val
    rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  · rintro ⟨t, a, eq⟩
    refine ⟨t⁻¹, Units.ext ?_⟩
    change Submodule.span A {(t⁻¹).val} = patch I u
    ext x
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨a.val * p r, ?_⟩
      rw [map_mul, Ideal.quotientMap_mk, eq, Algebra.smul_def, map_mul, mul_assoc,
        mul_left_comm (q t.val), ← map_mul q t.val, Units.mul_inv, map_one, mul_one]
    · rintro ⟨b, hb⟩
      have residueEq : q (t.val * x) = j ((a⁻¹).val * b) := by
        rw [map_mul j, hb, eq, ← mul_assoc, ← mul_assoc, ← map_mul j, Units.inv_mul,
          map_one, one_mul, map_mul q]
      obtain ⟨r, hr⟩ := liftBase conductor residueEq
      exact ⟨r, by rw [Algebra.smul_def, hr, mul_right_comm, Units.mul_inv, one_mul]⟩

end CommRing.Pic.Conductor

open CommRing.Pic.Conductor in
theorem _root_.CommRing.Pic.exists_boundaryHom_conductorSquare_exact
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [FaithfulSMul A B]
    (𝔠 : Ideal B) (h𝔠 : ∀ b ∈ 𝔠, b ∈ Set.range (algebraMap A B)) :
    ∃ δ : (B ⧸ 𝔠)ˣ →* CommRing.Pic A,
      (∀ u : (B ⧸ 𝔠)ˣ, ∃ I : Submodule A B,
        (∀ x : B, x ∈ I ↔ ∃ a : A,
          (u : B ⧸ 𝔠) * Ideal.Quotient.mk 𝔠 x = Ideal.Quotient.mk 𝔠 (algebraMap A B a)) ∧
        Nonempty ((δ u : CommRing.Pic A) ≃ₗ[A] ↥I)) ∧
      (∀ u : (B ⧸ 𝔠)ˣ, δ u = 1 ↔
        ∃ (t : Bˣ) (a : (A ⧸ 𝔠.comap (algebraMap A B))ˣ),
          (u : B ⧸ 𝔠) =
            Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (a : A ⧸ 𝔠.comap (algebraMap A B)) *
              Ideal.Quotient.mk 𝔠 (t : B)) ∧
      (∀ P : CommRing.Pic A, (∃ u, δ u = P) ↔
        CommRing.Pic.mapAlgebra A B P = 1 ∧
          CommRing.Pic.mapAlgebra A (A ⧸ 𝔠.comap (algebraMap A B)) P = 1) ∧
      (∀ (t : Bˣ) (a : (A ⧸ 𝔠.comap (algebraMap A B))ˣ),
        Ideal.Quotient.mk 𝔠 (t : B) =
            Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl (a : A ⧸ 𝔠.comap (algebraMap A B)) →
          ∃ s : Aˣ, algebraMap A B s = t) := by
  let f := lines h𝔠
  let π := Submodule.unitsToPic A B
  refine ⟨π.comp f, fun u => ⟨patch 𝔠 u, fun _ => residue 𝔠 u,
    ⟨Submodule.unitsToPicEquiv (f u)⟩⟩, kernel h𝔠, ?_, ?_⟩
  · intro P
    have test : CommRing.Pic.mapAlgebra A B P = 1 ↔ ∃ U, π U = P := by
      change P ∈ (CommRing.Pic.mapAlgebra A B).ker ↔ P ∈ (Submodule.unitsToPic A B).range
      rw [Submodule.range_unitsToPic]
      rfl
    rw [test]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨f u, rfl⟩, (trivialReduction h𝔠 (f u)).mpr ⟨u, rfl⟩⟩
    · rintro ⟨⟨U, rfl⟩, free⟩
      obtain ⟨u, rfl⟩ := (trivialReduction h𝔠 U).mp free
      exact ⟨u, rfl⟩
  · intro t a eq
    let reduce := Units.map (Ideal.Quotient.mk 𝔠).toMonoidHom
    let embed := Units.map (Ideal.quotientMap 𝔠 (algebraMap A B) le_rfl).toMonoidHom
    have agree : reduce t = embed a := Units.ext eq
    have inv : reduce t⁻¹ = embed a⁻¹ := by rw [map_inv, map_inv, agree]
    exact liftPair _ (FaithfulSMul.algebraMap_injective A B) t (liftBase h𝔠 eq)
      (liftBase h𝔠 (r := (a⁻¹).val) (congrArg Units.val inv))

end
