/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Cohomology.Cech.OrderedAffineCoverCechCup
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.MapAppUnitPullbackEqUnitPullbackComp
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DZeroEqUnitPullbackSubUnitPullback
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DEqDComapSliceEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DUnitPullback
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeBijectiveAlgebraMapSectionsPullback
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeMemRangeDZero

/-! # Degree-one classes and multiplication on an abelian scheme -/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf NeronModelInfra

namespace GoodReductionJacobian.AbelianSchemePropertyBundle

namespace CechAction

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

/-- A map with chosen lifts of the cover indices. -/
structure CechLift (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    (U : X.OrderedAffineCover) (V : Y.OrderedAffineCover) where
  /-- The underlying morphism. -/
  hom : X ⟶ Y
  /-- Compatibility with the structure maps. -/
  triangle : hom ≫ q = p
  /-- The chosen map on cover indices. -/
  idx : U.ι → V.ι
  /-- Each source open maps into the selected target open. -/
  sub : ∀ x, U.U x ≤ hom ⁻¹ᵁ V.U (idx x)

/-- Projection of one-cochains modulo coboundaries. -/
abbrev cl (p : X ⟶ Spec (.of k)) (U : X.OrderedAffineCover) :=
  (LinearMap.range ((OModulePresheaf.unit p).d U 0)).mkQ

variable {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {r : Z ⟶ Spec (.of k)}
  {U : X.OrderedAffineCover} {V : Y.OrderedAffineCover} {W : Z.OrderedAffineCover}

theorem vanishes (z : (OModulePresheaf.unit p).cochain U 1) :
    cl p U z = 0 ↔ z ∈ LinearMap.range ((OModulePresheaf.unit p).d U 0) :=
  Submodule.Quotient.mk_eq_zero (x := z) (p := LinearMap.range ((OModulePresheaf.unit p).d U 0))

namespace CechLift

variable (a : CechLift p q U V)

/-- Pullback of one-cochains along the chosen lift. -/
def pull (z : (OModulePresheaf.unit q).cochain V 1) :=
  unitPullback (πX := p) a.hom U V a.idx a.sub 1 z

theorem closed {z : (OModulePresheaf.unit q).cochain V 1}
    (hz : (OModulePresheaf.unit q).d V 1 z = 0) :
    (OModulePresheaf.unit p).d U 1 (a.pull z) = 0 :=
  closedUnitPullback p q a.hom a.triangle U V a.idx a.sub z hz

theorem pull_sub (z w : (OModulePresheaf.unit q).cochain V 1) :
    a.pull (z - w) = a.pull z - a.pull w := by
  obtain ⟨L, h⟩ := exists_linearMap_apply_eq_unitPullback p q a.hom a.triangle U V a.idx a.sub 1
  unfold pull
  rw [← h, map_sub, h, h]

/-- Composition of morphisms with their cover lifts. -/
def comp (b : CechLift q r V W) : CechLift p r U W where
  hom := a.hom ≫ b.hom
  triangle := by rw [Category.assoc, b.triangle, a.triangle]
  idx := b.idx ∘ a.idx
  sub x _ h := b.sub (a.idx x) (a.sub x h)

theorem pull_pull (b : CechLift q r V W) (z : (OModulePresheaf.unit r).cochain W 1) :
    a.pull (b.pull z) = (a.comp b).pull z :=
  unitPullbackAlong p q r a.hom b.hom rfl U V W a.idx b.idx a.sub b.sub (a.comp b).sub 1 z

/-- Only the underlying scheme map matters modulo boundaries. -/
theorem compare (b : CechLift p q U V) (h : a.hom = b.hom)
    {z : (OModulePresheaf.unit q).cochain V 1} (hz : (OModulePresheaf.unit q).d V 1 z = 0) :
    cl p U (a.pull z) = cl p U (b.pull z) := by
  rw [← sub_eq_zero, ← map_sub, vanishes]
  obtain ⟨g, _, i, hi⟩ := a
  obtain ⟨l, _, j, hj⟩ := b
  change g = l at h
  subst l
  exact exists_d_zero_eq_unitPullback_sub_unitPullback_of_d_one_eq_zero p q g U V i j hi hj z hz

theorem constant (e : Spec (.of k) ⟶ Y) (h : a.hom = p ≫ e)
    {z : (OModulePresheaf.unit q).cochain V 1} (hz : (OModulePresheaf.unit q).d V 1 z = 0) :
    cl p U (a.pull z) = 0 := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show e (IsLocalRing.closedPoint k) ∈ ⨆ i, V.U i by rw [V.iSup_eq_top]; trivial)
  have incl (j : U.ι) : U.U j ≤ a.hom ⁻¹ᵁ V.U i := by
    intro x _
    rw [h]
    change e (p x) ∈ V.U i
    exact (Subsingleton.elim (IsLocalRing.closedPoint k) (p x)) ▸ hi
  let b : CechLift p q U V := ⟨a.hom, a.triangle, fun _ => i, incl⟩
  have zero : b.pull z = 0 := by
    funext t
    exact unitPullback_apply_of_not_injective (πX := p) b.hom U V b.idx b.sub 1 z t
      (fun inj => (by decide : (0 : Fin 2) ≠ 1) (@inj 0 1 rfl))
  rw [a.compare b rfl hz, zero, map_zero]

end CechLift

variable {A : Scheme.{u}} {f : A ⟶ Spec (.of k)}

/-- Pair of endomorphisms viewed as a map to the fibre product. -/
abbrev grid (x y : SchemeHomOver f f) : A ⟶ pullback f f :=
  pullback.lift x.val y.val (x.property.trans y.property.symm)

/-- The point of the fibre product used for multiplication. -/
abbrev productPoint (L : RelativeGroupLaw k f) :=
  L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩
    ⟨pullback.snd f f, pullback.condition.symm⟩

theorem grid_base (x y : SchemeHomOver f f) :
    grid x y ≫ pullback.fst f f ≫ f = f := by
  rw [← Category.assoc, pullback.lift_fst, x.property]

theorem grid_mul (L : RelativeGroupLaw k f) (x y : SchemeHomOver f f) :
    grid x y ≫ (productPoint L).val = (L.mul f x y).val := by
  have eq := L.mul_natural _ _ (grid x y) (grid_base x y)
    ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩
  exact congrArg Subtype.val (eq.trans (congrArg₂ (L.mul f)
    (Subtype.ext (pullback.lift_fst _ _ _)) (Subtype.ext (pullback.lift_snd _ _ _))))

theorem unit_val (L : RelativeGroupLaw k f) :
    (L.one f).val = f ≫ (L.one (𝟙 _)).val :=
  congrArg Subtype.val (L.one_natural _ _ f (Category.comp_id f)).symm

end CechAction

open CechAction

theorem exists_d_eq_unitPullback_mul_sub_fst_sub_snd_of_d_one_eq_zero
    (k : Type u) [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (𝒦 : A.OrderedAffineCover)
    (𝒲 : (pullback f f).OrderedAffineCover) (lam₁ lam₂ lam₃ : 𝒲.ι → 𝒦.ι)
    (h₁ : ∀ w, 𝒲.U w ≤ pullback.fst f f ⁻¹ᵁ 𝒦.U (lam₁ w))
    (h₂ : ∀ w, 𝒲.U w ≤ pullback.snd f f ⁻¹ᵁ 𝒦.U (lam₂ w))
    (h₃ : ∀ w, 𝒲.U w ≤ (L.mul (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f,
      pullback.condition.symm⟩).val ⁻¹ᵁ 𝒦.U (lam₃ w))
    (z : (OModulePresheaf.unit f).cochain 𝒦 1) (hz : (OModulePresheaf.unit f).d 𝒦 1 z = 0) :
    ∃ b : (OModulePresheaf.unit (pullback.fst f f ≫ f)).cochain 𝒲 0,
      (OModulePresheaf.unit (pullback.fst f f ≫ f)).d 𝒲 0 b =
        OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (L.mul (pullback.fst f f ≫ f)
          ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩).val 𝒲 𝒦 lam₃ h₃ 1 z -
          OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (pullback.fst f f) 𝒲 𝒦 lam₁ h₁
            1 z -
          OModulePresheaf.unitPullback (πX := pullback.fst f f ≫ f) (pullback.snd f f) 𝒲 𝒦 lam₂ h₂
            1 z := by
  have : IsProper f := hA.proper
  let m : CechLift (pullback.fst f f ≫ f) f 𝒲 𝒦 :=
    ⟨(productPoint L).val, (productPoint L).property, lam₃, h₃⟩
  let x : CechLift (pullback.fst f f ≫ f) f 𝒲 𝒦 := ⟨pullback.fst f f, rfl, lam₁, h₁⟩
  let y : CechLift (pullback.fst f f ≫ f) f 𝒲 𝒦 :=
    ⟨pullback.snd f f, pullback.condition.symm, lam₂, h₂⟩
  let u := L.one f
  let t := schemeHomOverId f
  let i := grid t u
  let j := grid u t
  have ix : i ≫ pullback.fst f f = 𝟙 A := pullback.lift_fst _ _ _
  have jy : j ≫ pullback.snd f f = 𝟙 A := pullback.lift_snd _ _ _
  have iy : i ≫ pullback.snd f f = f ≫ (L.one (𝟙 _)).val :=
    (pullback.lift_snd _ _ _).trans (unit_val L)
  have jx : j ≫ pullback.fst f f = f ≫ (L.one (𝟙 _)).val :=
    (pullback.lift_fst _ _ _).trans (unit_val L)
  have : IsClosedImmersion i := by
    have : IsClosedImmersion (i ≫ pullback.fst f f) := by
      rw [ix]
      infer_instance
    exact IsClosedImmersion.of_comp i (pullback.fst f f)
  have : IsClosedImmersion j := by
    have : IsClosedImmersion (j ≫ pullback.snd f f) := by
      rw [jy]
      infer_instance
    exact IsClosedImmersion.of_comp j (pullback.snd f f)
  let a : CechLift f (pullback.fst f f ≫ f) (𝒲.preimage i) 𝒲 :=
    ⟨i, grid_base t u, id, fun _ => le_rfl⟩
  let b : CechLift f (pullback.fst f f ≫ f) (𝒲.preimage j) 𝒲 :=
    ⟨j, grid_base u t, id, fun _ => le_rfl⟩
  let c := m.pull z - x.pull z - y.pull z
  have closed : (OModulePresheaf.unit (pullback.fst f f ≫ f)).d 𝒲 1 c = 0 := by
    unfold c
    rw [map_sub, map_sub, m.closed hz, x.closed hz, y.closed hz,
      sub_zero, sub_zero]
  refine mem_range_d_zero_of_unitPullback_section_mem_range k f hA _ (L.one (𝟙 _)).property
    i j ix iy jx jy 𝒲 _ _ a.idx b.idx a.sub b.sub c closed ?_ ?_
  · change a.pull (m.pull z - x.pull z - y.pull z) ∈ _
    have eq : (a.comp m).hom = (a.comp x).hom :=
      (grid_mul L t u).trans ((congrArg Subtype.val (L.mul_one f t)).trans ix.symm)
    rw [← vanishes, CechLift.pull_sub, CechLift.pull_sub, CechLift.pull_pull, CechLift.pull_pull,
      CechLift.pull_pull, map_sub, map_sub, (a.comp m).compare (a.comp x) eq hz,
      (a.comp y).constant _ iy hz, sub_self, sub_zero]
  · change b.pull (m.pull z - x.pull z - y.pull z) ∈ _
    have eq : (b.comp m).hom = (b.comp y).hom :=
      (grid_mul L u t).trans ((congrArg Subtype.val (L.one_mul f t)).trans jy.symm)
    rw [← vanishes, CechLift.pull_sub, CechLift.pull_sub, CechLift.pull_pull, CechLift.pull_pull,
      CechLift.pull_pull, map_sub, map_sub, (b.comp m).compare (b.comp y) eq hz,
      (b.comp x).constant _ jx hz, sub_zero, sub_self]

end GoodReductionJacobian.AbelianSchemePropertyBundle
