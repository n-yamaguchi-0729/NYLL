/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Data.Fintype.EquivFin
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.Presentations.Profinite
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# Profinite presentations with a pro-p normal closure

In a profinite group, one can impose that a set normally generates a pro-`p` subgroup by
killing the pro-`p` residual core of its closed normal closure. This construction allows
additional relators and has the corresponding quotient universal property.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg.ProPResidual

open ProCGroups ProCGroups.Presentations ProCGroups.ProC
open scoped Topology

universe u v

variable {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

variable (p : ℕ) [Fact p.Prime] (wild relators : Set F)

/-- The closed normal subgroup imposing both the explicit relators and the pro-`p` condition. -/
def kernel : Subgroup F :=
  closedNormalClosure
    (relators ∪
      ((proCResidualCore (FiniteGroupClass.pGroup p) (closedNormalClosure wild)).map
        (closedNormalClosure wild).subtype : Set F))

/-- The defining kernel is normal. -/
instance kernel_normal : (kernel p wild relators).Normal := by
  unfold kernel
  infer_instance

/-- The defining kernel is closed. -/
theorem kernel_isClosed : IsClosed (kernel p wild relators : Set F) :=
  closedNormalClosure_isClosed _

/-- The quotient by the explicit relators and the pro-`p` condition. -/
abbrev Quotient := F ⧸ kernel p wild relators

/-- The quotient by the defining kernel is Hausdorff. -/
instance quotient_t2Space : T2Space (Quotient p wild relators) := by
  have : IsClosed (kernel p wild relators : Set F) := kernel_isClosed p wild relators
  infer_instance

/-- The quotient of a profinite source remains totally disconnected. -/
instance quotient_totallyDisconnectedSpace [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] : TotallyDisconnectedSpace (Quotient p wild relators) :=
  totallyDisconnectedSpace_quotient_closedNormal _ (kernel_isClosed p wild relators)

/-- The quotient projection. -/
def mk : F →ₜ* Quotient p wild relators :=
  { toMonoidHom := QuotientGroup.mk' (kernel p wild relators)
    continuous_toFun := QuotientGroup.continuous_mk }

/-- The projection is onto. -/
theorem mk_surjective : Function.Surjective (mk p wild relators) :=
  QuotientGroup.mk'_surjective _

/-- The projection kills each displayed relator. -/
theorem mk_relator {r : F} (hr : r ∈ relators) : mk p wild relators r = 1 := by
  apply (QuotientGroup.eq_one_iff (N := kernel p wild relators) r).2
  exact subset_closedNormalClosure _ (Or.inl hr)

private def restrictToSubgroup {G : Type v} [Group G] [TopologicalSpace G]
    (f : F →ₜ* G) (W : Subgroup F) (U : Subgroup G)
    (hf : ∀ w : W, f w.val ∈ U) : W →ₜ* U :=
  { toMonoidHom := (f.toMonoidHom.comp W.subtype).codRestrict U hf
    continuous_toFun :=
      (f.continuous_toFun.comp continuous_subtypeVal).subtype_mk hf }

section Profinite

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

/-- In the quotient the displayed wild elements have pro-`p` closed normal closure. -/
theorem closedNormalClosure_image_isProP :
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (mk p wild relators '' wild)) := by
  let W := closedNormalClosure wild
  let R := proCResidualCore (FiniteGroupClass.pGroup p) W
  let π := mk p wild relators
  let U := W.map π.toMonoidHom
  have hWcompact : CompactSpace W :=
    isCompact_iff_compactSpace.mp (closedNormalClosure_isClosed wild).isCompact
  have hRclosed : IsClosed (R : Set W) := proCResidualCore_isClosed _ W
  have hQuotientT2 : T2Space (W ⧸ R) := by infer_instance
  have hQuotientDisconnected : TotallyDisconnectedSpace (W ⧸ R) :=
    totallyDisconnectedSpace_quotient_closedNormal R hRclosed
  have hπW (w : W) : π w.val ∈ U := ⟨w.val, w.property, rfl⟩
  let f := restrictToSubgroup π W U hπW
  have hfR : R ≤ f.toMonoidHom.ker := by
    intro w hw
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    change π w.val = 1
    apply (QuotientGroup.eq_one_iff (N := kernel p wild relators) w.val).2
    exact subset_closedNormalClosure _ (Or.inr ⟨w, hw, rfl⟩)
  let fQuotient := QuotientGroup.liftₜ R f hfR
  have hfQuotient : Function.Surjective fQuotient := by
    intro u
    rcases u.property with ⟨w, hw, hwu⟩
    refine ⟨QuotientGroup.mk' R ⟨w, hw⟩, ?_⟩
    change QuotientGroup.liftₜ R f hfR (QuotientGroup.mk' R ⟨w, hw⟩) = u
    rw [QuotientGroup.liftₜ_apply_mk]
    exact Subtype.ext hwu
  have hWproP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (W ⧸ R) :=
    proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation p)
  have hU : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) U :=
    HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
      hWproP fQuotient hfQuotient
  have hNormalImage : (Subgroup.normalClosure wild).map π.toMonoidHom =
      Subgroup.normalClosure (π '' wild) :=
    Subgroup.map_normalClosure wild π.toMonoidHom (mk_surjective p wild relators)
  have hImage : U = closedNormalClosure (π '' wild) := by
    apply le_antisymm
    · apply Subgroup.map_topologicalClosure_le_of_map_le π.continuous_toFun
      · rw [hNormalImage]
        exact Subgroup.le_topologicalClosure _
      · exact closedNormalClosure_isClosed _
    · change (Subgroup.normalClosure (π '' wild)).topologicalClosure ≤ U
      rw [← hNormalImage]
      apply Subgroup.topologicalClosure_minimal
      · exact Subgroup.map_mono (Subgroup.le_topologicalClosure (Subgroup.normalClosure wild))
      · exact ((closedNormalClosure_isClosed wild).isCompact.image π.continuous_toFun).isClosed
  change HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
    (closedNormalClosure (π '' wild))
  rw [← hImage]
  exact hU

end Profinite

section Lift

variable [CompactSpace F]
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- Every map satisfying the relator and pro-`p` conditions kills the defining kernel. -/
theorem kernel_le_ker (f : F →ₜ* G)
    (hRelators : ∀ r ∈ relators, f r = 1)
    (hWild : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (f '' wild))) :
    kernel p wild relators ≤ f.toMonoidHom.ker := by
  let W := closedNormalClosure wild
  let U := closedNormalClosure (f '' wild)
  have hWcompact : CompactSpace W :=
    isCompact_iff_compactSpace.mp (closedNormalClosure_isClosed wild).isCompact
  have hfW : W ≤ U.comap f.toMonoidHom := by
    apply closedNormalClosure_le_closed_normal
    · exact (closedNormalClosure_isClosed (f '' wild)).preimage f.continuous_toFun
    · intro w hw
      exact subset_closedNormalClosure _ ⟨w, hw, rfl⟩
  let fW := restrictToSubgroup f W U (fun w => hfW w.property)
  have hR : proCResidualCore (FiniteGroupClass.pGroup p) W ≤ fW.toMonoidHom.ker := by
    intro w hw
    apply MonoidHom.mem_ker.mpr
    apply hWild.eq_of_forall_openNormalSubgroupInClass_quotient_eq
    intro N
    let Q := U ⧸ (N.val : Subgroup U)
    have hQ : Finite Q ∧ IsPGroup p Q := N.property
    let : Finite Q := hQ.1
    let : Fintype Q := Fintype.ofFinite Q
    let : Small.{u} Q := Small.mk' ((Fintype.equivFin Q).trans Equiv.ulift.symm)
    let S := Shrink.{u} Q
    let e : S ≃* Q := Shrink.mulEquiv
    let : TopologicalSpace S := ⊥
    let : DiscreteTopology S := ⟨rfl⟩
    have hS : FiniteGroupClass.pGroup p S :=
      ⟨Finite.of_equiv Q e.symm.toEquiv, hQ.2.of_surjective e.symm.toMonoidHom e.symm.surjective⟩
    let d : Q →ₜ* S := ⟨e.symm.toMonoidHom, continuous_of_discreteTopology⟩
    let q := d.comp (OpenNormalSubgroup.quotientProj N.val)
    have hl : (q.comp fW) w = 1 := MonoidHom.mem_ker.mp
      (proCResidualCore_le_ker_of_continuousMonoidHom_to_proC
        (FiniteGroupClass.pGroup_hereditary p) (q.comp fW)
        (HasOpenNormalBasisInClass.of_finite_discrete_mem hS) hw)
    apply e.symm.injective
    change (q.comp fW) w = q 1
    rw [hl, map_one]
  unfold kernel
  apply closedNormalClosure_le_closed_normal (ContinuousMonoidHom.isClosed_ker f)
  rintro r (hr | ⟨w, hw, rfl⟩)
  · exact MonoidHom.mem_ker.mpr (hRelators r hr)
  · have hfWOne := MonoidHom.mem_ker.mp (hR hw)
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val hfWOne)

/-- A continuous map killing the relators and sending the wild set into a pro-`p` closed
normal closure descends to the quotient. -/
def lift (f : F →ₜ* G) (hRelators : ∀ r ∈ relators, f r = 1)
    (hWild : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (f '' wild))) : Quotient p wild relators →ₜ* G :=
  QuotientGroup.liftₜ (kernel p wild relators) f (kernel_le_ker p wild relators f hRelators hWild)

/-- The lift agrees with the original map on representatives. -/
@[simp] theorem lift_mk (f : F →ₜ* G) (hRelators : ∀ r ∈ relators, f r = 1)
    (hWild : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (f '' wild))) (x : F) :
    lift p wild relators f hRelators hWild (mk p wild relators x) = f x :=
  rfl

end Lift

section Ext

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- The lift is determined by its values on the quotient representatives. -/
theorem hom_ext {f g : Quotient p wild relators →ₜ* G}
    (h : ∀ x : F, f (mk p wild relators x) = g (mk p wild relators x)) : f = g := by
  apply ContinuousMonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := mk_surjective p wild relators y
  exact h x

end Ext

end JannsenWingberg.ProPResidual

end
