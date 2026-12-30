/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.Evaluation

/-!
# Cochains of the system of functions on a covering

The product over base simplices of the products over possible labels
is the product over labeled simplices. This comparison commutes with
the cosimplicial structure and with pullback along arbitrary base maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe u s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{u} A] [HasProducts.{u} A]
  (L : LocalSystem X A) (M : A) {i j : SimplexCategory}

/-- Regard a section of the product system as an ordinary cochain on the covering. -/
def flatten (i : SimplexCategory) :
    (L.functions M).sections i ⟶ (constant (L.homCover M) M).sections i :=
  Pi.lift (fun z : L.Labeled M (op i) ↦ (L.functions M).eval z.1 ≫ L.coordinate M z.2)

@[reassoc]
theorem flatten_eval (x : X.obj (op i)) (f : L.fiber x ⟶ M) :
    L.flatten M i ≫ (constant (L.homCover M) M).eval (n := i) ⟨x, f⟩ =
      (L.functions M).eval x ≫ L.coordinate M f :=
  Pi.lift_comp_π _ _

/-- Reassemble the labels over each base simplex into one product. -/
def unflatten (i : SimplexCategory) :
    (constant (L.homCover M) M).sections i ⟶ (L.functions M).sections i :=
  Pi.lift (fun x : X.obj (op i) ↦ Pi.lift (fun f : L.fiber x ⟶ M ↦
    (constant (L.homCover M) M).eval (n := i) ⟨x, f⟩))

@[reassoc]
theorem unflatten_eval (x : X.obj (op i)) (f : L.fiber x ⟶ M) :
    L.unflatten M i ≫ (L.functions M).eval x ≫ L.coordinate M f =
      (constant (L.homCover M) M).eval (n := i) ⟨x, f⟩ := by
  unfold unflatten eval coordinate
  erw [← Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]

/-- The product comparison in a fixed simplicial dimension. -/
def labelSectionsIso (i : SimplexCategory) :
    (L.functions M).sections i ≅ (constant (L.homCover M) M).sections i where
  hom := L.flatten M i
  inv := L.unflatten M i
  hom_inv_id := by
    refine (L.functions M).sections_ext fun x ↦ ?_
    refine Pi.hom_ext _ _ fun f ↦ ?_
    erw [Category.assoc, Category.assoc (L.flatten M i), L.unflatten_eval M x f,
      L.flatten_eval M x f, Category.id_comp]
    rfl
  inv_hom_id := by
    refine (constant (L.homCover M) M).sections_ext fun ⟨x, f⟩ ↦ ?_
    erw [Category.assoc, L.flatten_eval M x f, L.unflatten_eval M x f, Category.id_comp]

/-- Compatibility with every simplicial operator. -/
theorem flatten_naturality (a : i ⟶ j) :
    (L.functions M).sectionsMap a ≫ L.flatten M j =
      L.flatten M i ≫ (constant (L.homCover M) M).sectionsMap a := by
  refine (constant (L.homCover M) M).sections_ext fun ⟨y, g⟩ ↦ ?_
  erw [Category.assoc, L.flatten_eval M y g, (L.functions M).sectionsMap_eval_assoc a (y := y) rfl,
    Category.assoc, L.transport_coordinate M,
    (constant (L.homCover M) M).sectionsMap_eval a (y := ⟨y, g⟩) rfl]
  exact ((congrArg (L.flatten M i ≫ ·) (Category.comp_id _)).trans
    (L.flatten_eval M (X.map a.op y) (L.transport a rfl ≫ g))).symm

/-- The comparison before forming the alternating coface complex. -/
def labelIso :
    (L.functions M).cosimplicial ≅ (constant (L.homCover M) M).cosimplicial :=
  NatIso.ofComponents (L.labelSectionsIso M) (fun a ↦ L.flatten_naturality M a)

/-- Pullback of sections of the product system agrees with ordinary pullback
of cochains on the change of covering. -/
theorem labelIso_pull (f : Y ⟶ X) :
    (L.functions M).pull f ≫ ((L.pullback f).labelIso M).hom =
      (L.labelIso M).hom ≫ (constant (L.homCover M) M).pull (L.homCoverMap M f) := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  refine (constant ((L.pullback f).homCover M) M).sections_ext fun ⟨y, g⟩ ↦ ?_
  erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc,
    (L.pullback f).flatten_eval M y g, (L.functions M).pullSections_eval_assoc,
    (constant (L.homCover M) M).pullSections_eval]
  exact (L.flatten_eval M (f.app (op n) y) g).symm

end EtaleHomotopy.LocalSystem
