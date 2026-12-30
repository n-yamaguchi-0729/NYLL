/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.KPiOne.Comparison.FiniteActions
public import StacksFrontier.AlgebraicGeometry.ContinuousCohomology.InvariantsDeltaForget
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.GlobalSectionsInvariants
public import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.Precomp
public import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.ElementwiseEffaceable

/-!
# Continuous cohomology of finite discrete actions

For a compact group every positive-degree class dies upon embedding
the coefficient module in a coinduced module from an open subgroup.
This module is still finite. Hence continuous cohomology is a universal
δ-functor even on the category of finite discrete modules.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Stacks.ContinuousCohomology Stacks.GroupCohomology

universe u v w

namespace AlgebraicGeometry.EtaleKPiOne

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- Invariants are unchanged on forgetting the ℤ-module structure. -/
def finiteInvariantsIso :
    (finiteAction G).ι ⋙ continuousModuleRingInvariants.{0, u, u} ℤ G ⋙
        forget₂ (ModuleCat ℤ) AddCommGrpCat ≅
      (finiteActionEquiv G).functor ⋙ ContinuousGAddCommGrp.finiteInvariants G :=
  NatIso.ofComponents (fun _ ↦ AddEquiv.toAddCommGrpIso
    { toFun := fun x ↦ ⟨x.val, fun g ↦ x.property g⟩
      invFun := fun x ↦ ⟨x.val, fun g ↦ x.property g⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl })
    (fun _ ↦ rfl)

variable {G} {A : Type v} [Category.{w} A] [Abelian A]
  (e : A ≌ (ContinuousGAddCommGrp.isFinite.{u, u} G).FullSubcategory)

/-- Read a finite group with continuous action as a discrete ℤ-module. -/
def actionEquiv : A ≌ (finiteAction G).FullSubcategory :=
  e.trans (finiteActionEquiv G).symm

/-- The associated discrete continuous module, in the coefficient category
of `continuousGroupCohomology`. -/
def discreteModule : A ⥤ ContinuousGModule.{u, u} G :=
  (actionEquiv e).functor ⋙ (finiteAction G).ι ⋙ continuousModuleForget ℤ G

variable [IsTopologicalGroup G]

/-- The δ-functor of continuous group cohomology on finite objects. -/
def groupDelta : DeltaFunctor A (ModuleCat.{u} ℤ) :=
  have : (actionEquiv e).functor.Additive := Functor.additive_of_preserves_binary_products _
  (invariantsDelta.{0, u, 0} ℤ (G := G)).precomp
    ((actionEquiv e).functor ⋙ (finiteAction G).ι)

/-- In every degree the underlying groups are continuous group cohomology. -/
def groupDeltaIso (q : ℕ) :
    (groupDelta e).functor q ⋙ forget₂ (ModuleCat ℤ) AddCommGrpCat ≅
      discreteModule e ⋙ continuousGroupCohomologyFunctor G q :=
  Functor.isoWhiskerLeft ((actionEquiv e).functor ⋙ (finiteAction G).ι)
    (invariantsDeltaForgetIso.{0, u, 0} ℤ q)

/-- The zeroth derived functor of continuous invariants returns invariants. -/
def derivedInvariantsZeroIso (R : Type) [CommRing R] :
    (invariantsDelta.{0, u, 0} R (G := G)).functor 0 ≅
      continuousModuleRingInvariants.{0, u, u} R G :=
  eqToIso (invariantsDelta_functor_eq.{0, u, 0} R (G := G) 0) ≪≫
    (continuousModuleRingInvariants.{0, u, u} R G).rightDerivedZeroIsoSelf

/-- Degree zero identifies naturally with invariants. -/
def groupDeltaZeroIso :
    (groupDelta e).functor 0 ⋙ forget₂ (ModuleCat ℤ) AddCommGrpCat ≅
      e.functor ⋙ ContinuousGAddCommGrp.finiteInvariants G :=
  Functor.isoWhiskerLeft ((actionEquiv e).functor ⋙ (finiteAction G).ι)
    (Functor.isoWhiskerRight
      (derivedInvariantsZeroIso (G := G) ℤ)
      (forget₂ (ModuleCat ℤ) AddCommGrpCat)) ≪≫
    Functor.isoWhiskerLeft (actionEquiv e).functor (finiteInvariantsIso G) ≪≫
    Functor.isoWhiskerLeft e.functor (Functor.isoWhiskerRight
      (finiteActionEquiv G).counitIso (ContinuousGAddCommGrp.finiteInvariants G))

/-- Continuous cohomology can be effaced one class at a time within the
finite modules, by coinduction from an open subgroup. -/
instance [CompactSpace G] : (groupDelta e).ElementwiseEffaceable where
  exists_mono {M} {n} c := by
    let E := actionEquiv e
    let N := E.functor.obj M
    obtain ⟨V, h⟩ := exists_map_coindUnit_eq_zero.{0, u, 0} ℤ n N.obj c
    have : Finite N.obj.obj.obj.V := N.property
    let P : (finiteAction G).FullSubcategory :=
      ⟨(coind.{0, u, 0} ℤ V).obj N.obj,
        show Finite ((G ⧸ (V : Subgroup G)) → N.obj.obj.obj.V) by infer_instance⟩
    let j : N ⟶ P := ObjectProperty.homMk (coindUnit.{0, u, 0} ℤ V N.obj)
    have : Mono j := (finiteAction G).ι.mono_of_mono_map
      (mono_coindUnit.{0, u, 0} ℤ V N.obj)
    let i := E.functor.preimage (j ≫ (E.counitIso.app P).inv)
    have hi : E.functor.map i = j ≫ (E.counitIso.app P).inv := E.functor.map_preimage _
    refine ⟨E.inverse.obj P, i, E.functor.mono_of_mono_map (by rw [hi]; infer_instance), ?_⟩
    let H := (finiteAction G).ι ⋙ (invariantsDelta.{0, u, 0} ℤ (G := G)).functor (n + 1)
    change H.map (E.functor.map i) c = 0
    rw [hi, Functor.map_comp]
    exact (congrArg (fun z ↦ H.map (E.counitIso.app P).inv z) (show H.map j c = 0 from h)).trans
      (map_zero _)

end AlgebraicGeometry.EtaleKPiOne
