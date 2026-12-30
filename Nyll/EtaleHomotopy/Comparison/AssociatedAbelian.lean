/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.AssociatedFrame
public import Nyll.EtaleHomotopy.Comparison.Lift

/-!
# Associated sheaves of abelian groups

When a group acts by additive automorphisms, the equivariant labels
form a subgroup. The vertex coordinates identify the group of sections
with the product of the fiber groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.PrincipalFibration

open Labels Comparison

variable {X : SimplicialObject Scheme.{u}} {G : Type u} [Group G]
  (P : PrincipalFibration G X) {A : Ab.{u}} (ρ : G →* Aut A)

namespace Associated

/-- Equivariant labels form a subgroup of the locally constant functions. -/
def equivariantSubgroup (V : EtaleOpen X) :
    AddSubgroup (ULift.{u + 1} (Labels (domain P V) A)) where
  carrier := {b | Equivariant P (((forget Ab).mapAut A).comp ρ) b.down}
  zero_mem' g _ := (map_zero (ρ g).asIso.inv.hom).symm
  add_mem' {a b} ha hb g z := by
    change a.down _ + b.down _ = (ρ g).asIso.inv.hom (a.down z + b.down z)
    rw [ha g z, hb g z, map_add]
    rfl
  neg_mem' {a} ha g z := by
    change -a.down _ = (ρ g).asIso.inv.hom (-a.down z)
    rw [ha g z, map_neg]
    rfl

/-- Restrict the equivariant functions along a morphism of opens. -/
def equivariantRestriction {V W : EtaleOpen X} (f : V ⟶ W) :
    AddCommGrpCat.of (equivariantSubgroup P ρ W) ⟶
      AddCommGrpCat.of (equivariantSubgroup P ρ V) :=
  AddCommGrpCat.ofHom
    { toFun := fun a ↦ ⟨⟨pull (SiteMap.map P.p f).left a.val.down⟩,
        Equivariant.pull P _ a.property f⟩
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- The presheaf of equivariant functions with abelian coefficients. -/
def associatedAbelianPresheaf : (EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1} where
  obj V := AddCommGrpCat.of (equivariantSubgroup P ρ V.unop)
  map f := equivariantRestriction P ρ f.unop
  map_id V := (forget Ab).map_injective
    ((P.associatedSheaf (((forget Ab).mapAut A).comp ρ)).obj.map_id V)
  map_comp f g := (forget Ab).map_injective
    ((P.associatedSheaf (((forget Ab).mapAut A).comp ρ)).obj.map_comp f g)

end Associated

open EtaleHomotopy.PrincipalFibration.Associated

/-- The abelian sheaf associated to a group action on an abelian group. -/
def associatedAbelianSheaf : AbelianSheaf X :=
  ⟨associatedAbelianPresheaf P ρ, (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab)).mpr
    (P.associatedSheaf (((forget Ab).mapAut A).comp ρ)).property⟩

variable [LocallyNoetherianLevels X] {U : SimplicialHypercover X}
  (e : P.descent.Frame U.augmentation)

/-- Evaluation in a vertex chart is a group homomorphism. -/
def equivariantEvaluation {V : EtaleOpen X} (p : V ⟶ U.vertexOpen)
    (x : ConnectedComponents V.left) :
    (P.associatedAbelianSheaf ρ).obj.obj (op V) ⟶ liftAb.obj A :=
  AddCommGrpCat.ofHom
    { toFun := fun a ↦ valueEquiv P (((forget Ab).mapAut A).comp ρ) e p a x
      map_zero' := by
        obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe x
        rfl
      map_add' := by
        intro a b
        obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe x
        rfl }

/-- The vertex frame with additive evaluations. -/
def associatedAbelianFrame :
    EtaleFrame (P.associatedAbelianSheaf ρ).obj U.vertexOpen (liftAb.obj A) where
  eval p := P.equivariantEvaluation ρ e p
  isLimit {V} p := by
    let F := forget Ab.{u + 1}
    letI : ReflectsLimitsOfSize.{u, u} F := reflectsLimits_of_reflectsIsomorphisms
    exact isLimitOfIsLimitFanMkObj F (fun _ : ConnectedComponents V.left ↦ liftAb.obj A)
      (P.equivariantEvaluation ρ e p)
      ((P.associatedFrame (((forget Ab).mapAut A).comp ρ) e).isLimit p)
  naturality g p x := (forget Ab).map_injective
    ((P.associatedFrame (((forget Ab).mapAut A).comp ρ) e).naturality g p x)

end EtaleHomotopy.PrincipalFibration
