/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.EtaleCochains
public import Nyll.EtaleHomotopy.Site.SectionsCone

/-!
# Sections and zeroth cohomology of the alternating cochains

The equivalence below records the actual restriction map on vertices.
It works for presheaves and needs no injectivity assumption.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open EtaleOpen

variable {X : SimplicialObject Scheme.{u}} (F : (EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1})

/-- The differential in degree zero tests the equality of the two cofaces. -/
theorem wholeCochains_d_zero :
    (wholeCochains F).d 0 1 = coface F 0 - coface F 1 := by
  rw [wholeCochains_d F 0, Fin.sum_univ_two]
  change (1 : ℤ) • coface F 0 + (-1 : ℤ) • coface F 1 = _
  rw [one_smul, neg_smul, one_smul, sub_eq_add_neg]

namespace Sections

variable {R : Ab.{u + 1}}

/-- Evaluation of a cone on the whole zero-simplices. -/
abbrev vertex (a : (Functor.const _).obj R ⟶ F) : R ⟶ (wholeCochains F).X 0 :=
  a.app (op ((whole X).obj (op ⦋0⦌)))

theorem vertex_d (a : (Functor.const _).obj R ⟶ F) :
    vertex F a ≫ (wholeCochains F).d 0 1 = 0 := by
  let c : Cone F := ⟨R, a⟩
  rw [wholeCochains_d_zero, Preadditive.comp_sub, sub_eq_zero]
  exact (c.w (face X 0).op).trans (c.w (face X 1).op).symm

theorem vertex_ext {a b : (Functor.const _).obj R ⟶ F}
    (h : vertex F a = vertex F b) : a = b := by
  let c : Cone F := ⟨R, a⟩
  let d : Cone F := ⟨R, b⟩
  apply NatTrans.ext
  funext U
  let i := ⦋0⦌.const U.unop.level.unop 0
  exact (c.w (U.unop.toWhole i.op).op).symm.trans
    ((congrArg (· ≫ F.map (U.unop.toWhole i.op).op) h).trans (d.w (U.unop.toWhole i.op).op))

/-- A compatible family is a cocycle in degree zero. -/
def vertexClass (a : (Functor.const _).obj R ⟶ F) : R ⟶ (wholeCochains F).homology 0 :=
  (wholeCochains F).liftCycles (vertex F a) 1 (CochainComplex.next ℕ 0) (vertex_d F a) ≫
    (wholeCochains F).isoHomologyπ₀.hom

theorem vertexClass_ι (a : (Functor.const _).obj R ⟶ F) :
    vertexClass F a ≫ (wholeCochains F).isoHomologyπ₀.inv ≫ (wholeCochains F).iCycles 0 =
      vertex F a := by
  rw [vertexClass, Category.assoc, Iso.hom_inv_id_assoc, HomologicalComplex.liftCycles_i]

/-- Global sections with values in any abelian group identify with degree-zero classes. -/
def vertexEquiv (R : Ab.{u + 1}) :
    ((Functor.const _).obj R ⟶ F) ≃ (R ⟶ (wholeCochains F).homology 0) :=
  Equiv.ofBijective (vertexClass F) (by
    constructor
    · intro a b h
      apply vertex_ext
      rw [← vertexClass_ι, ← vertexClass_ι F b, h]
    · intro z
      let K := wholeCochains F
      let t := z ≫ K.isoHomologyπ₀.inv ≫ K.iCycles 0
      have ht : t ≫ coface F 0 = t ≫ coface F 1 := by
        rw [← sub_eq_zero, ← Preadditive.comp_sub, ← wholeCochains_d_zero]
        change (_ ≫ _ ≫ K.iCycles 0) ≫ K.d 0 1 = 0
        rw [Category.assoc, Category.assoc, HomologicalComplex.iCycles_d, comp_zero, comp_zero]
      let s : Fork (coface F 0) (coface F 1) := Fork.ofι t ht
      refine ⟨(cone F s).π, ?_⟩
      apply (cancel_mono (K.isoHomologyπ₀.inv ≫ K.iCycles 0)).mp
      exact (vertexClass_ι F _).trans (cone_π_zero F s))

end Sections

/-- Maps from the constant sheaf correspond to degree-zero classes on whole levels. -/
def wholeCochainsHomEquiv (R : Ab.{u + 1}) (G : AbelianSheaf X) :
    ((constantSheaf (etaleTopology X) _).obj R ⟶ G) ≃
      (R ⟶ (wholeCochains G.obj).homology 0) :=
  ((sheafificationAdjunction (etaleTopology X) Ab.{u + 1}).homEquiv _ G).trans
    (Sections.vertexEquiv G.obj R)

end EtaleHomotopy
