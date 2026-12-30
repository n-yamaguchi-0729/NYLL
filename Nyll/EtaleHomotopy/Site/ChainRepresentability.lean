/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.PresheafResolution

/-!
# The universal property of one degree of the simplex resolution

Maps out of the presheaf of chains in degree `n` are determined by
the image of the identity simplex on the whole object in that degree.
This identifies the sheafified term by an adjunction, without assuming
that the simplicial étale site is subcanonical.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits Opposite
open scoped Simplicial

namespace SimplexResolution

open EtaleOpen

noncomputable section

variable {X : SimplicialObject Scheme.{u}} (R : Ab.{u + 1}) {n : ℕ}
  (U : EtaleOpen X)

/-- Inclusion of the summand of an operator with source the degree of `U`. -/
abbrev ι (a : U.level ⟶ op ⦋n⦌) : R ⟶ (term X R n).obj (op U) :=
  (SSet.stdSimplex.{0}.obj U.level.unop).ιChainComplex
    (SSet.stdSimplex.objEquiv.symm a.unop)

@[reassoc]
theorem ι_map {V : EtaleOpen X} (a : U.level ⟶ op ⦋n⦌) (f : V ⟶ U) :
    ι R U a ≫ (term X R n).map f.op = ι R V (f.base ≫ a) :=
  SSet.ι_chainComplexMap_f _ _ (SSet.stdSimplex.map f.base.unop) R
    (SSet.stdSimplex.objEquiv.symm a.unop)

/-- A map on the sum is determined by all simplex operators. -/
theorem term_ext {Y : Ab.{u + 1}} {f g : (term X R n).obj (op U) ⟶ Y}
    (h : ∀ a : U.level ⟶ op ⦋n⦌, ι R U a ≫ f = ι R U a ≫ g) : f = g := by
  apply SSet.chainComplex_hom_ext
  intro x
  exact h (SSet.stdSimplex.objEquiv x).op

variable {R} {F : (EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1}}
  (g : R ⟶ F.obj (op ((whole X).obj (op ⦋n⦌))))

/-- Propagate the value on the identity to every summand by restriction. -/
def desc (V : EtaleOpen X) : (term X R n).obj (op V) ⟶ F.obj (op V) :=
  Sigma.desc fun x : (SSet.stdSimplex.{0}.obj V.level.unop) _⦋n⦌ ↦
    g ≫ F.map (V.toWhole (SSet.stdSimplex.objEquiv x).op).op

@[reassoc]
theorem ι_desc (a : U.level ⟶ op ⦋n⦌) :
    ι R U a ≫ desc g U = g ≫ F.map (U.toWhole a).op :=
  Sigma.ι_comp_desc _ _

/-- Extension of the prescribed image of the identity simplex. -/
def lift : term X R n ⟶ F where
  app V := desc g V.unop
  naturality {V W} f := by
    apply term_ext R V.unop
    intro a
    rw [ι_desc_assoc, ← F.map_comp,
      show (V.unop.toWhole a).op ≫ f = (f.unop ≫ V.unop.toWhole a).op from rfl,
      comp_toWhole]
    exact (ι_map_assoc R V.unop a f.unop (desc g W.unop)).trans (ι_desc _ _ _)

/-- The Yoneda equivalence for the chain presheaf. -/
def homEquiv (X : SimplicialObject Scheme.{u}) (R : Ab.{u + 1}) (n : ℕ)
    (F : (EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1}) :
    (term X R n ⟶ F) ≃ (R ⟶ F.obj (op ((whole X).obj (op ⦋n⦌)))) where
  toFun f := ι R ((whole X).obj (op ⦋n⦌)) (𝟙 _) ≫ f.app _
  invFun g := lift g
  left_inv f := by
    apply NatTrans.ext
    funext V
    apply term_ext R V.unop
    intro a
    change _ ≫ desc _ V.unop = _
    rw [ι_desc, Category.assoc, ← f.naturality, ← Category.assoc, ι_map, toWhole_base,
      Category.comp_id]
  right_inv g := by
    change _ ≫ desc g _ = _
    rw [ι_desc, show toWhole _ (𝟙 _) = 𝟙 _ from toWhole_eq (𝟙 _), op_id,
      F.map_id, Category.comp_id]

end

end SimplexResolution

end EtaleHomotopy
