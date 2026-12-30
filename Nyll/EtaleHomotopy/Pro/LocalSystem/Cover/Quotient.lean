/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.Evaluation
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The cokernel of evaluation is a local system

Cokernels can be taken simplex by simplex. We retain the pointwise
splitting of the sequence since products of such sequences are exact
without any assumption about arbitrary products preserving epimorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u s

namespace EtaleHomotopy.LocalSystem

variable {X : SSet.{u}} {A : Type s} [Category.{u} A] [Abelian A]
  {L B : LocalSystem X A} (e : L ⟶ B)

/-- The diagram of cokernels at individual simplices. -/
def quotientDiagram : X.Elementsᵒᵖ ⥤ A where
  obj x := cokernel (e.hom.app x)
  map {x y} a := cokernel.map _ _ (L.obj.map a) (B.obj.map a) (e.hom.naturality a)
  map_id x := by
    refine (cancel_epi (cokernel.π (e.hom.app x))).mp ?_
    rw [cokernel.π_desc, B.obj.map_id, Category.id_comp, Category.comp_id]
  map_comp {x _ _} a b := by
    refine (cancel_epi (cokernel.π (e.hom.app x))).mp ?_
    rw [cokernel.π_desc, B.obj.map_comp, Category.assoc, cokernel.π_desc_assoc,
      Category.assoc, cokernel.π_desc]

/-- Pointwise cokernel with the induced invertible transport maps. -/
def quotient : LocalSystem X A :=
  ⟨quotientDiagram e, fun {x y} a ↦ by
    have := L.property a
    have := B.property a
    exact (cokernel.mapIso (e.hom.app x) (e.hom.app y) (asIso (L.obj.map a))
      (asIso (B.obj.map a)) (e.hom.naturality a).symm).isIso_hom⟩

/-- The canonical projection to the pointwise cokernel. -/
def quotientMap : B ⟶ quotient e :=
  ObjectProperty.homMk
    { app x := cokernel.π (e.hom.app x)
      naturality := fun _ _ _ ↦ (cokernel.π_desc _ _ _).symm }

@[reassoc]
theorem comp_quotientMap (x : X.Elementsᵒᵖ) :
    e.hom.app x ≫ (quotientMap e).hom.app x = 0 :=
  cokernel.condition (e.hom.app x)

/-- A retraction of a component splits the cokernel sequence there. -/
def quotientSplitting (x : X.Elementsᵒᵖ) (r : B.obj.obj x ⟶ L.obj.obj x)
    (h : e.hom.app x ≫ r = 𝟙 _) :
    (ShortComplex.mk _ _ (comp_quotientMap e x)).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction _ (ShortComplex.cokernelSequence_exact (e.hom.app x))
    r h (inferInstanceAs (Epi (cokernel.π (e.hom.app x))))

end EtaleHomotopy.LocalSystem
