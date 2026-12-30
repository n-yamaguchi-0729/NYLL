/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.AssociatedCoordinate

/-!
# Vertex frames for associated sheaves

On every test open over the vertices, an equivariant function is
determined by its restriction to the distinguished section. Conversely
any label on the test open extends by the inverse group action.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.PrincipalFibration

open Labels

variable {X : SimplicialObject Scheme.{u}} {G : Type u} [Group G]
  (P : PrincipalFibration G X) {S : Type u} (ρ : G →* Aut S) {U : SimplicialHypercover X}
  (e : P.descent.Frame U.augmentation) {V : EtaleOpen X} (p : V ⟶ U.vertexOpen)

namespace Associated

/-- The restriction of an equivariant function to the distinguished section. -/
def labelAtOrigin (v : (P.associatedSheaf ρ).obj.obj (op V)) : Labels V.left S :=
  pull (origin P e p) v.val.down

theorem valueViaCoordinate (v : (P.associatedSheaf ρ).obj.obj (op V)) (z : domain P V) :
    v.val.down z = (ρ (coordinate P e p z)).asIso.inv (labelAtOrigin P ρ e p v (base P V z)) := by
  have h : Equivariant P ρ v.val.down := v.property
  exact (congrArg v.val.down (origin_act P e p z).symm).trans
    (h _ (origin P e p (base P V z)))

/-- Extend by equivariance from the distinguished section. -/
def ofOriginLabel (v : Labels V.left S) : (P.associatedSheaf ρ).obj.obj (op V) := by
  let b : Labels (domain P V) S :=
    ⟨_, (coordinate P e p).isLocallyConstant.comp₂ (pull (base P V) v).isLocallyConstant
      (fun g x ↦ (ρ g).asIso.inv x)⟩
  refine ⟨⟨b⟩, ?_⟩
  intro g z
  change (ρ (coordinate P e p (act P V g z))).asIso.inv (v (base P V (act P V g z))) =
    (ρ g).asIso.inv (b z)
  rw [← pull_apply, coordinate_act, ← Scheme.Hom.comp_apply, act_base,
    mul_apply, map_mul]
  rfl

/-- Equivariant functions in a vertex chart are functions on the open. -/
def originLabelEquiv : (P.associatedSheaf ρ).obj.obj (op V) ≃ Labels V.left S where
  toFun := labelAtOrigin P ρ e p
  invFun := ofOriginLabel P ρ e p
  left_inv v := Subtype.ext (ULift.ext (LocallyConstant.ext fun z ↦
    (valueViaCoordinate P ρ e p v z).symm))
  right_inv v := by
    apply LocallyConstant.ext
    intro z
    change (ρ (coordinate P e p (origin P e p z))).asIso.inv (v (base P V (origin P e p z))) =
      v z
    rw [← pull_apply, coordinate_origin, ← Scheme.Hom.comp_apply, origin_base,
      one_apply, map_one]
    rfl

variable [LocallyNoetherianLevels X]

/-- Equivariant functions in a vertex chart, expressed componentwise. -/
def valueEquiv :
    (P.associatedSheaf ρ).obj.obj (op V) ≃ (ConnectedComponents V.left → ULift.{u + 1} S) := by
  have := ComponentSections.isLocallyNoetherian V
  refine (originLabelEquiv P ρ e p).trans
    ⟨fun v x ↦ ⟨onComponents v x⟩, fun w ↦ ofComponents fun x ↦ (w x).down,
      fun _ ↦ rfl, ?_⟩
  intro w
  funext x
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe x
  rfl

end Associated

open EtaleHomotopy.PrincipalFibration.Associated

/-- A vertex frame of the principal fibration induces one of its associated sheaf. -/
def associatedFrame [LocallyNoetherianLevels X] :
    EtaleFrame (P.associatedSheaf ρ).obj U.vertexOpen (uliftFunctor.{u + 1, u}.obj S) where
  eval p x := ↾fun v ↦ valueEquiv P ρ e p v x
  isLimit {V} p := by
    refine IsLimit.ofIsoLimit
      (Types.productLimitCone.{u, u + 1} (fun _ : ConnectedComponents V.left ↦
        ULift.{u + 1} S)).isLimit (Cone.ext (valueEquiv P ρ e p).toIso.symm ?_)
    intro i
    exact ((valueEquiv P ρ e p).toIso.inv_hom_id_assoc
      (↾fun v : ConnectedComponents V.left → ULift.{u + 1} S ↦ v i.as)).symm
  naturality g p x := by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe x
    apply ConcreteCategory.hom_ext
    intro v
    exact congrArg (fun f ↦ ULift.up (v.val.down (f z))) (origin_map P e p g)

end EtaleHomotopy.PrincipalFibration
