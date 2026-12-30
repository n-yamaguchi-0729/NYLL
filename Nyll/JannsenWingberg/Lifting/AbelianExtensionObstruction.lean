/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Nyll.GaloisCohomology.Topology.ContinuousCorestriction
public import Nyll.GaloisCohomology.Topology.DiscreteGroupH2
public import Nyll.GaloisCohomology.Topology.DiscreteOriginalH2Naturality

/-! # The continuous degree-two obstruction to lifting through an abelian kernel -/

public section

noncomputable section

namespace JannsenWingberg.AbelianExtension

open CategoryTheory ContinuousCohomology TopRep ContRepresentation
open scoped IsMulCommutative Topology

universe u

section ContinuousPrimitive

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem cocycle_ext (X : TopRep.{u} ℤ G) {z w : cocycles.{0, u, u} X 2}
    (h : ∀ a b, dehomogenizeIntegralTwo X z (a, b) =
      dehomogenizeIntegralTwo X w (a, b)) : z = w := by
  let K := homogeneousCochains X
  let F := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  apply (ModuleCat.mono_iff_injective (F.map (K.iCycles 2))).mp inferInstance
  change K.iCycles 2 z = K.iCycles 2 w
  apply Subtype.ext
  ext a b c
  rw [homogeneousIntegralTwo_apply, homogeneousIntegralTwo_apply, h]

private theorem class_eq_zero_iff_continuous_primitive (X : TopRep.{u} ℤ G)
    (hAction : Continuous (fun ga : G × X => X.ρ ga.1 ga.2)) (z : cocycles.{0, u, u} X 2) :
    π.{0, u, u} X 2 z = 0 ↔ ∃ b : C(G, X), ∀ g h : G,
      dehomogenizeIntegralTwo X z (g, h) = X.ρ g (b h) - b (g * h) + b g := by
  let K := homogeneousCochains X
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := exists_boundary_of_π_eq_zero X 1 z hz
    refine ⟨w.val 1, fun g h => ?_⟩
    have hEval := congrArg (fun f : K.X 2 => f.val 1 g (g * h)) hw
    rw [dehomogenizeBoundary_one_apply] at hEval
    exact hEval.symm
  · rintro ⟨b, hb⟩
    let w : K.X 1 := ⟨ContinuousMap.curry
      ⟨fun ga : G × G => X.ρ ga.1 (b (ga.1⁻¹ * ga.2)),
        hAction.comp (continuous_fst.prodMk
          (b.continuous.comp (continuous_fst.inv.mul continuous_snd)))⟩, by
      intro g
      ext x y
      change X.ρ g (X.ρ (g⁻¹ * x) (b ((g⁻¹ * x)⁻¹ * (g⁻¹ * y)))) =
        X.ρ x (b (x⁻¹ * y))
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left,
        show (g⁻¹ * x)⁻¹ * (g⁻¹ * y) = x⁻¹ * y by group]⟩
    have hw : (K.d 1 2).hom w = K.iCycles 2 z := by
      apply Subtype.ext
      ext a g h
      rw [congrArg (fun f => f a g h) (homogeneousCochains.d_apply X 1 w)]
      change X.ρ g (b (g⁻¹ * h)) - (X.ρ a (b (a⁻¹ * h)) - X.ρ a (b (a⁻¹ * g))) =
        (K.iCycles 2 z).val a g h
      rw [homogeneousIntegralTwo_apply, hb]
      rw [show a⁻¹ * g * (g⁻¹ * h) = a⁻¹ * h by group, map_add, map_sub,
        ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
      abel
    have hz : K.toCycles 1 2 w = z := by
      let F := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
      apply (ModuleCat.mono_iff_injective (F.map (K.iCycles 2))).mp inferInstance
      exact (ConcreteCategory.congr_hom (K.toCycles_i 1 2) w).trans hw
    rw [← hz]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 1 2) w

end ContinuousPrimitive

section Extension

variable {E Q : Type u} [Group E] [TopologicalSpace E] [DiscreteTopology E]
  [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
  (q : E →ₜ* Q) [IsMulCommutative q.toMonoidHom.ker]
  (s : Q → E) (hs : ∀ x, q (s x) = x)

omit [DiscreteTopology E] [DiscreteTopology Q] in
private theorem conjugation_eq (x y : E) (h : q x = q y) :
    MulAut.conjNormal (H := q.toMonoidHom.ker) x = MulAut.conjNormal y := by
  let a : q.toMonoidHom.ker := ⟨x * y⁻¹, MonoidHom.mem_ker.mpr (by
    change q (x * y⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel])⟩
  apply MulEquiv.ext
  intro b
  apply Subtype.ext
  change x * b.val * x⁻¹ = y * b.val * y⁻¹
  have hc := congrArg (fun c : q.toMonoidHom.ker => c.val)
    (mul_comm a (MulAut.conjNormal y b))
  change (x * y⁻¹) * (y * b.val * y⁻¹) = (y * b.val * y⁻¹) * (x * y⁻¹) at hc
  calc
    x * b.val * x⁻¹ = (x * y⁻¹) * (y * b.val * y⁻¹) * (x * y⁻¹)⁻¹ := by group
    _ = y * b.val * y⁻¹ := by rw [hc, mul_inv_cancel_right]

/-- Conjugation through representatives defines the quotient action on the abelian kernel. -/
@[expose] def coefficient : TopRep.{u} ℤ Q :=
  TopRep.of <| ContRepresentation.ofMonoidHom
    { toFun := fun x =>
        { toLinearMap :=
            (MulAut.conjNormal (H := q.toMonoidHom.ker) (s x)).toMonoidHom.toAdditive.toIntLinearMap
          cont := continuous_of_discreteTopology }
      map_one' := by
        apply ContinuousLinearMap.ext
        intro a
        apply Additive.toMul.injective
        change MulAut.conjNormal (s 1) a.toMul = a.toMul
        rw [conjugation_eq q (s 1) 1 ((hs 1).trans (map_one q).symm), map_one, MulAut.one_apply]
      map_mul' := fun x y => by
        apply ContinuousLinearMap.ext
        intro a
        apply Additive.toMul.injective
        change MulAut.conjNormal (s (x * y)) a.toMul =
          MulAut.conjNormal (s x) (MulAut.conjNormal (s y) a.toMul)
        have h : q (s (x * y)) = q (s x * s y) := by simp only [map_mul, hs]
        rw [conjugation_eq q (s (x * y)) (s x * s y) h, map_mul, MulAut.mul_apply] }

omit [DiscreteTopology Q] in
/-- The quotient acts on the kernel by conjugation by any lift. -/
theorem coefficient_action (e : E) (a : Additive q.toMonoidHom.ker) :
    (coefficient.{u} q s hs).ρ (q e) a = Additive.ofMul (MulAut.conjNormal e a.toMul) := by
  change Additive.ofMul (MulAut.conjNormal (s (q e)) a.toMul) = _
  rw [conjugation_eq q (s (q e)) e (hs (q e))]

omit [DiscreteTopology E] [DiscreteTopology Q] [IsMulCommutative q.toMonoidHom.ker] in
private def factor (x y : Q) : q.toMonoidHom.ker :=
  ⟨s x * s y * (s (x * y))⁻¹, MonoidHom.mem_ker.mpr (by
    change q (s x * s y * (s (x * y))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hs, hs, hs, mul_inv_cancel])⟩

private def factorCocycle :
    groupCohomology.cocycles₂ (underlyingIntegralRep (coefficient.{u} q s hs)) := by
  let X := coefficient.{u} q s hs
  let f : Q × Q → underlyingIntegralRep X := fun xy => Additive.ofMul (factor q s hs xy.1 xy.2)
  refine ⟨f, (groupCohomology.mem_cocycles₂_iff f).mpr ?_⟩
  intro x y z
  apply Additive.toMul.injective
  apply Subtype.ext
  change (s (x * y) * s z * (s ((x * y) * z))⁻¹) * (s x * s y * (s (x * y))⁻¹) =
    (s x * (s y * s z * (s (y * z))⁻¹) * (s x)⁻¹) *
      (s x * s (y * z) * (s (x * (y * z)))⁻¹)
  have hComm := congrArg (fun a : q.toMonoidHom.ker => a.val)
    (mul_comm (factor q s hs (x * y) z) (factor q s hs x y))
  change (s (x * y) * s z * (s (x * y * z))⁻¹) * (s x * s y * (s (x * y))⁻¹) =
    (s x * s y * (s (x * y))⁻¹) * (s (x * y) * s z * (s (x * y * z))⁻¹) at hComm
  rw [hComm, mul_assoc x y z]
  group

private def cocycle : cocycles.{0, u, u} (coefficient.{u} q s hs) 2 := by
  let X : TopRep.{u} ℤ Q := coefficient.{u} q s hs
  let c : groupCohomology.cocycles₂ (underlyingIntegralRep X) := factorCocycle q s hs
  exact Classical.choose (dehomogenizeIntegralTwo_surjective.{u} (G := Q) X c)

private theorem cocycle_value (x y : Q) :
    dehomogenizeIntegralTwo (coefficient.{u} q s hs) (cocycle q s hs) (x, y) =
      Additive.ofMul (factor q s hs x y) := by
  let X := coefficient.{u} q s hs
  have h : dehomogenizeIntegralTwo X (cocycle q s hs) = factorCocycle q s hs :=
    (dehomogenizeIntegralTwo_surjective.{u} (G := Q) X (factorCocycle q s hs)).choose_spec
  exact DFunLike.congr_fun h (x, y)

/-- The cohomology class of the section factor set in the actual conjugation representation. -/
def extensionClass : continuousCohomology.{0, u, u} 2 (coefficient.{u} q s hs) :=
  π.{0, u, u} (coefficient.{u} q s hs) 2 (cocycle q s hs)

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (r : G →ₜ* Q)

omit [DiscreteTopology E] [DiscreteTopology Q] [IsMulCommutative q.toMonoidHom.ker]
  [IsTopologicalGroup G] in
private theorem corrected_mul_iff (a : G → q.toMonoidHom.ker) (x y : G) :
    (a (x * y)).val * s (r (x * y)) = (a x).val * s (r x) * ((a y).val * s (r y)) ↔
      a (x * y) = a x * MulAut.conjNormal (s (r x)) (a y) * factor q s hs (r x) (r y) := by
  have h : (a x * MulAut.conjNormal (s (r x)) (a y) * factor q s hs (r x) (r y)).val *
      s (r (x * y)) = (a x).val * s (r x) * ((a y).val * s (r y)) := by
    change (a x).val * (s (r x) * (a y).val * (s (r x))⁻¹) *
      (s (r x) * s (r y) * (s (r x * r y))⁻¹) * s (r (x * y)) = _
    rw [map_mul r]
    group
  rw [← h, mul_right_cancel_iff]
  exact Subtype.val_injective.eq_iff

omit [IsTopologicalGroup G] in
/-- The kernel action pulled back along a continuous homomorphism remains continuous. -/
theorem coefficient_action_continuous :
    let A := TopRep.res r.toMonoidHom (coefficient.{u} q s hs)
    Continuous (fun ga : G × A => A.ρ ga.1 ga.2) := by
  let K := Additive q.toMonoidHom.ker
  let F : Q × K → K := fun qa => Additive.ofMul (MulAut.conjNormal (s qa.1) qa.2.toMul)
  let g : G × K → Q × K := fun ga => (r ga.1, ga.2)
  have hF : Continuous F := by
    let : DiscreteTopology K := inferInstanceAs (DiscreteTopology (Additive q.toMonoidHom.ker))
    exact continuous_of_discreteTopology
  have hg : Continuous g := (r.continuous_toFun.comp continuous_fst).prodMk continuous_snd
  exact hF.comp hg

/-- The obstruction class pulled back along the given map to the quotient. -/
def pullbackClass : continuousCohomology.{0, u, u} 2
    (TopRep.res r.toMonoidHom (coefficient.{u} q s hs)) :=
  ContinuousCohomology.map.{0, u, u} r (𝟙 _) 2 (extensionClass q s hs)

/-- Restricting the obstruction to an open subgroup uses the restricted lifting map. -/
theorem openRestriction_pullbackClass (U : OpenSubgroup G) :
    let i := ProCGroups.ContinuousMonoidHom.subtype U.toSubgroup
    openRestriction (TopRep.res r.toMonoidHom (coefficient.{u} q s hs)) U 2
      (pullbackClass q s hs r) = pullbackClass q s hs (r.comp i) := by
  intro i
  let X := coefficient.{u} q s hs
  exact map_comp_eq_apply (X := X) r i (r.comp i) (𝟙 _) (𝟙 _) (𝟙 _)
    (fun _ => rfl) (fun _ => rfl) 2 (extensionClass q s hs)

/-- A continuous lift exists exactly when the factor-set class pulls back to zero. -/
theorem exists_lift_iff_extensionClass_eq_zero :
    (∃ f : G →ₜ* E, q.comp f = r) ↔ pullbackClass q s hs r = 0 := by
  let X := coefficient.{u} q s hs
  let Y := TopRep.res r.toMonoidHom X
  let i : TopRep.res r.toMonoidHom X ⟶ Y := 𝟙 Y
  let z := cocyclesMap.{0, u, u} r i 2 (cocycle q s hs)
  have hClass : ContinuousCohomology.map.{0, u, u} r i 2 (extensionClass q s hs) =
      π.{0, u, u} Y 2 z :=
    ConcreteCategory.congr_hom (π_map.{0, u, u} r i 2) (cocycle q s hs)
  have hAction : Continuous (fun ga : G × Y => Y.ρ ga.1 ga.2) :=
    coefficient_action_continuous q s hs r
  let value (x y : G) : Y := Additive.ofMul (factor q s hs (r x) (r y))
  have hZ (x y : G) : dehomogenizeIntegralTwo Y z (x, y) = value x y := by
    rw [dehomogenizeIntegralTwo_apply]
    change ((homogeneousCochains Y).iCycles 2 (cocyclesMap.{0, u, u} r i 2 (cocycle q s hs))).val
      1 x (x * y) = _
    rw [mappedRelativeCocycle_apply, map_one, map_mul]
    change dehomogenizeIntegralTwo X (cocycle q s hs) (r x, r y) = _
    exact cocycle_value q s hs (r x) (r y)
  change (∃ f : G →ₜ* E, q.comp f = r) ↔
    ContinuousCohomology.map.{0, u, u} r i 2 (extensionClass q s hs) = 0
  rw [hClass, class_eq_zero_iff_continuous_primitive Y hAction z]
  constructor
  · rintro ⟨f, hf⟩
    have hf' (g : G) : q (f g) = r g := DFunLike.congr_fun hf g
    let a (g : G) : q.toMonoidHom.ker :=
      ⟨f g * (s (r g))⁻¹, MonoidHom.mem_ker.mpr (by
        change q (f g * (s (r g))⁻¹) = 1
        rw [map_mul, map_inv, hf', hs, mul_inv_cancel])⟩
    let v (g : G) : Y := Additive.ofMul (a g)
    have ha : Continuous v :=
      (f.continuous_toFun.mul
        (continuous_of_discreteTopology.comp r.continuous_toFun).inv).subtype_mk _
    refine ⟨⟨fun g => -v g, ha.neg⟩, ?_⟩
    intro x y
    have hx (g : G) : (a g).val * s (r g) = f g := inv_mul_cancel_right (f g) (s (r g))
    have hm := (corrected_mul_iff q s hs r a x y).mp (by rw [hx, hx, hx, map_mul])
    have hAdd := congrArg (fun k : q.toMonoidHom.ker => Additive.ofMul k) hm
    change v (x * y) = v x + Y.ρ x (v y) + value x y at hAdd
    rw [hZ]
    change _ = Y.ρ x (-v y) - (-v (x * y)) + (-v x)
    rw [map_neg, hAdd]
    abel
  · rintro ⟨b, hb⟩
    let a (g : G) : q.toMonoidHom.ker := Additive.toMul (-b g)
    let f (g : G) : E := (a g).val * s (r g)
    have hMul (x y : G) : f (x * y) = f x * f y := by
      apply (corrected_mul_iff q s hs r a x y).mpr
      apply Additive.ofMul.injective
      change -b (x * y) = -b x + Y.ρ x (-b y) + value x y
      have hFactor : value x y = Y.ρ x (b y) - b (x * y) + b x :=
        (hZ x y).symm.trans (hb x y)
      rw [hFactor, map_neg]
      abel
    let F : G →ₜ* E :=
      { toFun := f
        map_one' := by
          have h := hMul 1 1
          rw [one_mul] at h
          exact mul_left_cancel (h.symm.trans (mul_one (f 1)).symm)
        map_mul' := hMul
        continuous_toFun := (continuous_subtypeVal.comp b.continuous.neg).mul
          (continuous_of_discreteTopology.comp r.continuous_toFun) }
    refine ⟨F, ContinuousMonoidHom.ext fun g => ?_⟩
    change q ((a g).val * s (r g)) = r g
    rw [map_mul, show q (a g).val = 1 from MonoidHom.mem_ker.mp (a g).property, hs, one_mul]

section Naturality

variable {E' : Type u} [Group E'] [TopologicalSpace E'] [DiscreteTopology E']
  (q' : E' →ₜ* Q) [IsMulCommutative q'.toMonoidHom.ker]
  (t : Q → E') (ht : ∀ x, q' (t x) = x)
  (f : E →ₜ* E') (hf : ∀ e, q' (f e) = q e) (hst : ∀ x, f (s x) = t x)

private def kernelMap : q.toMonoidHom.ker →* q'.toMonoidHom.ker where
  toFun := fun a => ⟨f a.val, MonoidHom.mem_ker.mpr (by
    change q' (f a.val) = 1
    rw [hf]
    exact MonoidHom.mem_ker.mp a.property)⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' := fun a b => Subtype.ext (map_mul f a.val b.val)

/-- A map of extensions over the same quotient induces the kernel map on their coefficients. -/
def coefficientMap : coefficient.{u} q s hs ⟶ coefficient.{u} q' t ht := by
  let k := kernelMap q q' f hf
  refine TopRep.ofHom
    { toLinearMap := k.toAdditive.toIntLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' := fun x => ?_ }
  apply ContinuousLinearMap.ext
  intro a
  apply Additive.toMul.injective
  apply Subtype.ext
  change f (s x * a.toMul.val * (s x)⁻¹) = t x * f a.toMul.val * (t x)⁻¹
  simp only [map_mul, map_inv, hst]

omit [DiscreteTopology Q] in
/-- The coefficient map has the original extension map as its underlying function. -/
theorem coefficientMap_apply_val (a : Additive q.toMonoidHom.ker) :
    (coefficientMap q s hs q' t ht f hf hst a).toMul.val = f a.toMul.val := by
  change f a.toMul.val = f a.toMul.val
  rfl

/-- Compatible sections in a map of extensions give the corresponding map of obstruction classes. -/
theorem map_extensionClass :
    ContinuousCohomology.map.{0, u, u} (X := coefficient.{u} q s hs) (ContinuousMonoidHom.id Q)
      (coefficientMap q s hs q' t ht f hf hst) 2 (extensionClass q s hs) =
        extensionClass q' t ht := by
  let X := coefficient.{u} q s hs
  let Z := coefficient.{u} q' t ht
  let idQ := ContinuousMonoidHom.id Q
  let m : TopRep.res idQ.toMonoidHom X ⟶ Z := coefficientMap q s hs q' t ht f hf hst
  let z := cocyclesMap.{0, u, u} (X := X) idQ m 2 (cocycle q s hs)
  change ContinuousCohomology.map.{0, u, u} (X := X) idQ m 2 (extensionClass q s hs) =
    extensionClass q' t ht
  have hMap : ContinuousCohomology.map.{0, u, u} (X := X) idQ m 2 (extensionClass q s hs) =
      π.{0, u, u} Z 2 z :=
    ConcreteCategory.congr_hom (π_map.{0, u, u} (X := X) idQ m 2) (cocycle q s hs)
  rw [hMap, extensionClass]
  apply congrArg (π.{0, u, u} Z 2)
  apply cocycle_ext Z
  intro x y
  have hEval : dehomogenizeIntegralTwo Z z (x, y) =
      m (dehomogenizeIntegralTwo X (cocycle q s hs) (x, y)) :=
    mappedRelativeCocycle_apply (X := X) (Y := Z) idQ m (cocycle q s hs) 1 x (x * y)
  rw [hEval, cocycle_value, cocycle_value]
  apply Additive.toMul.injective
  apply Subtype.ext
  change f (s x * s y * (s (x * y))⁻¹) = t x * t y * (t (x * y))⁻¹
  simp only [map_mul, map_inv, hst]

/-- The compatibility of obstruction classes persists after pullback along a continuous map. -/
theorem map_restricted_extensionClass :
    let X := TopRep.res r.toMonoidHom (coefficient.{u} q s hs)
    let Y := TopRep.res r.toMonoidHom (coefficient.{u} q' t ht)
    let m : X ⟶ Y := (TopRep.resFunctor r.toMonoidHom).map
      (coefficientMap q s hs q' t ht f hf hst)
    ContinuousCohomology.map.{0, u, u} (X := X) (Y := Y) (ContinuousMonoidHom.id G) m 2
      (pullbackClass q s hs r) = pullbackClass q' t ht r := by
  let idQ := ContinuousMonoidHom.id Q
  let idG := ContinuousMonoidHom.id G
  let X := coefficient.{u} q s hs
  let Y := coefficient.{u} q' t ht
  let XR := TopRep.res r.toMonoidHom X
  let YR := TopRep.res r.toMonoidHom Y
  let m := coefficientMap q s hs q' t ht f hf hst
  let mr : XR ⟶ YR := (TopRep.resFunctor r.toMonoidHom).map m
  let iX := 𝟙 XR
  let iY := 𝟙 YR
  let x := extensionClass q s hs
  change ContinuousCohomology.map.{0, u, u} (X := XR) (Y := YR) idG mr 2
    (ContinuousCohomology.map.{0, u, u} (X := X) r iX 2 x) =
    ContinuousCohomology.map.{0, u, u} (X := Y) r iY 2 (extensionClass q' t ht)
  calc
    _ = ContinuousCohomology.map.{0, u, u} (X := X) (Y := YR) r mr 2 x :=
      ContinuousCohomology.map_comp_eq_apply (X := X) (Y := XR) (Z := YR) r idG r iX mr mr
        (fun _ => rfl) (fun _ => rfl) 2 x
    _ = ContinuousCohomology.map.{0, u, u} (X := Y) (Y := YR) r iY 2
        (ContinuousCohomology.map.{0, u, u} (X := X) (Y := Y) idQ m 2 x) :=
      (ContinuousCohomology.map_comp_eq_apply (X := X) (Y := Y) (Z := YR) idQ r r m iY mr
        (fun _ => rfl) (fun _ => rfl) 2 x).symm
    _ = _ := by rw [map_extensionClass q s hs q' t ht f hf hst]

/-- An injective map in degree two promotes a lower lift to a lift through the upper extension. -/
theorem exists_lift_of_lower_lift_of_h2_injective
    (hLower : ∃ g : G →ₜ* E', q'.comp g = r) :
    let X := TopRep.res r.toMonoidHom (coefficient.{u} q s hs)
    let Y := TopRep.res r.toMonoidHom (coefficient.{u} q' t ht)
    let m : X ⟶ Y := (TopRep.resFunctor r.toMonoidHom).map
      (coefficientMap q s hs q' t ht f hf hst)
    Function.Injective (ContinuousCohomology.map.{0, u, u} (X := X) (Y := Y)
      (ContinuousMonoidHom.id G) m 2) → ∃ g : G →ₜ* E, q.comp g = r := by
  intro X Y m hInjective
  apply (exists_lift_iff_extensionClass_eq_zero q s hs r).mpr
  apply hInjective
  rw [map_zero]
  exact (map_restricted_extensionClass q s hs r q' t ht f hf hst).trans
    ((exists_lift_iff_extensionClass_eq_zero q' t ht r).mp hLower)

end Naturality

end Extension

end JannsenWingberg.AbelianExtension
