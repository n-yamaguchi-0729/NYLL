/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Classification

/-!
# Naturality of the classification of local systems

To pull back a system represented on one stage of the target, choose a
representative of the corresponding component of the pro-morphism.
Precomposition of its monodromy uses the very same representative.
This applies to arbitrary pointed pro-morphisms.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy.ProSSet

/-- Compute pullback along a pro-morphism by representing its component
at the stage on which the local system is given. -/
theorem systems_map_stage {A : Type s} [Category.{v} A] {X Y : Pro.{w, t} SSet.{u}}
    (f : X ⟶ Y) {i : X.I} {j : Y.I} {a : X.diagram.obj i ⟶ Y.diagram.obj j}
    (h : X.stage i a = f.app j) (L : LocalSystem (Y.diagram.obj j) A) :
    (systems A).map f.op (systemAt Y j L) = systemAt X i (L.pullback a) := by
  let F := localSystemClasses A ⋙ uliftFunctor.{w}
  exact congrArg (fun g : F.obj (op (Y.diagram.obj j)) ⟶ Pro.extendObj F X ↦
    g (ULift.up L.isoClass)) ((Pro.extendι_map F f j).trans (congrArg (Pro.extendClass F X) h.symm))

variable {A : Type s} [Category.{u} A] {T : A}

/-- Conjugacy classes of representations are contravariantly functorial
by precomposition of the pro-group homomorphisms. -/
def representationClassesFunctor (T : A) :
    (Pro.{w, t} GrpCat.{u})ᵒᵖ ⥤ Type (max w u) where
  obj G := RepresentationClasses G.unop T
  map f := TypeCat.ofHom (Quotient.map f.unop.pull (by
    rintro ρ σ ⟨α, h⟩
    exact ⟨α, (f.unop.pull_post (conjugation α) ρ).symm.trans (congrArg f.unop.pull h)⟩))
  map_id G := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨ρ, rfl⟩ := Quotient.exists_rep x
    exact congrArg (Quotient.mk (representationSetoid G.unop T)) (Pro.Hom.id_pull ρ)
  map_comp {G H K} f g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨ρ, rfl⟩ := Quotient.exists_rep x
    exact congrArg (Quotient.mk (representationSetoid K.unop T))
      (Pro.Hom.comp_pull g.unop f.unop ρ)

variable {P Q : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌))}

namespace FramedSystem

variable (L : FramedSystem Q T)

/-- Pull back a framed representative along a pointed map of stages. -/
def pullbackStage (P : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌))) (i : P.I)
    (a : P.diagram.obj i ⟶ Q.diagram.obj L.index) : FramedSystem P T where
  index := i
  system := L.system.pullback a.right
  frame := L.system.fiberPullbackIso _ (map_baseVertex a) ≪≫ L.frame

variable (f : P ⟶ Q) {i : P.I} {a : P.diagram.obj i ⟶ Q.diagram.obj L.index}

/-- The pullback at the chosen stage represents the pullback of the
underlying local system on the pro-simplicial set. -/
theorem systemClass_pullbackStage (h : P.stage i a = f.app L.index) :
    (systems A).map ((Pro.map (Under.forget _)).map f).op L.systemClass =
      (L.pullbackStage P i a).systemClass :=
  systems_map_stage ((Pro.map (Under.forget _)).map f) (i := i) (j := L.index) (a := a.right)
    (congrArg (Pro.mapTo (Under.forget _) P) h) L.system

/-- Pullback at the chosen stage induces precomposition with the
homomorphism of fundamental pro-groups. -/
theorem representationClass_pullbackStage (h : P.stage i a = f.app L.index) :
    (representationClassesFunctor T).map (π₁.map f).op L.representationClass =
      (L.pullbackStage P i a).representationClass := by
  have e : (π₁.obj P).stage i (simplicialπ₁.map a) = (π₁.map f).app L.index :=
    congrArg (Pro.mapTo simplicialπ₁ P) h
  have r : (L.pullbackStage P i a).representation = simplicialπ₁.map a ≫ L.representation :=
    congrArg GrpCat.ofHom (L.system.representationAt_pullback _ (map_baseVertex a) L.frame)
  refine congrArg (Quotient.mk (representationSetoid (π₁.obj P) T)) ?_
  change (π₁.obj P).post L.representation ((π₁.map f).app L.index) =
    (π₁.obj P).stage i (L.pullbackStage P i a).representation
  exact (congrArg ((π₁.obj P).post L.representation) e.symm).trans
    (congrArg ((π₁.obj P).stage i) r.symm)

end FramedSystem

/-- Pullback along a pointed pro-morphism preserves the prescribed
isomorphism class of the fiber. -/
noncomputable def systemsWithFiberFunctor (T : A) :
    (Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌)))ᵒᵖ ⥤ Type (max w u s) where
  obj P := systemsWithFiber P.unop T
  map f := TypeCat.ofHom fun x ↦ ⟨(systems A).map ((Pro.map (Under.forget _)).map f.unop).op
    x.val, by
      obtain ⟨L, e⟩ := x.property
      obtain ⟨i, a, h⟩ := Pro.Hom.exists_stage f.unop L.index
      exact ⟨L.pullbackStage _ i a, (L.systemClass_pullbackStage f.unop h).symm.trans
        (congrArg _ e)⟩⟩
  map_id P := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact ConcreteCategory.congr_hom (((Pro.map (Under.forget _)).op ⋙ systems A).map_id P) x.val
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact ConcreteCategory.congr_hom
      (((Pro.map (Under.forget _)).op ⋙ systems A).map_comp f g) x.val

/-- Classification of local systems commutes with pullback along every
pointed pro-morphism between systems of connected simplicial sets. -/
theorem systemsWithFiberEquiv_naturality
    [∀ i : P.I, (P.diagram.obj i).right.IsPreconnected]
    [∀ j : Q.I, (Q.diagram.obj j).right.IsPreconnected]
    (f : P ⟶ Q) (x : systemsWithFiber Q T) :
    systemsWithFiberEquiv P T ((systemsWithFiberFunctor T).map f.op x) =
      (representationClassesFunctor T).map (π₁.map f).op (systemsWithFiberEquiv Q T x) := by
  obtain ⟨_, L, rfl⟩ := x
  obtain ⟨i, a, h⟩ := Pro.Hom.exists_stage f L.index
  have e : (systemsWithFiberFunctor T).map f.op ⟨L.systemClass, L, rfl⟩ =
      (⟨_, L.pullbackStage P i a, rfl⟩ : systemsWithFiber P T) :=
    Subtype.ext (L.systemClass_pullbackStage f h)
  rw [e, systemsWithFiberEquiv_apply, systemsWithFiberEquiv_apply,
    L.representationClass_pullbackStage f h]

end EtaleHomotopy.ProSSet
