/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Sections
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Algebra.Category.Grp.AB

/-!
# Chains of the presheaf of sections

In each degree the chains of a diagram on the small étale site are free
on the corresponding representable. In particular, evaluation on the
identity simplex gives the universal property used in Friedlander §3.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram

variable {X T S : Scheme.{u}} (U : EtaleDiagram X allDegrees)

/-- Restrict simplices over a commutative triangle. -/
def restrictSections {p : S ⟶ X} {q : T ⟶ X} (g : T ⟶ S) (h : g ≫ p = q) :
    U.sections p ⟶ U.sections q where
  app n := TypeCat.ofHom fun x ↦ ⟨g ≫ x.val, by rw [Category.assoc, x.property, h]⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (Category.assoc g x.val _).symm

/-- Sections of the augmented diagram on the small étale site. -/
def sectionPresheaf : X.Etaleᵒᵖ ⥤ SSet.{u} where
  obj V := U.sections V.unop.hom
  map f := U.restrictSections f.unop.left (MorphismProperty.Over.w f.unop)
  map_id V := by
    apply NatTrans.ext
    funext n
    exact ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Category.id_comp x.val)
  map_comp f g := by
    apply NatTrans.ext
    funext n
    exact ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Category.assoc _ _ x.val)

variable (R : Ab.{u + 1})

/-- The complex of chains before sheafification, evaluated on étale opens. -/
abbrev sectionChains : X.Etaleᵒᵖ ⥤ ChainComplex Ab.{u + 1} ℕ :=
  U.sectionPresheaf ⋙ (SSet.chainComplexFunctor Ab.{u + 1}).obj R

/-- The presheaf of chains in a single degree. -/
abbrev chainTerm (n : ℕ) : X.Etaleᵒᵖ ⥤ Ab.{u + 1} :=
  U.sectionChains R ⋙ HomologicalComplex.eval _ _ n

/-- The étale object representing the simplices in degree `n`. -/
abbrev levelOpen (n : ℕ) : X.Etale := Scheme.Etale.mk (U.π n trivial)

/-- The universal simplex at a level of the diagram. -/
def universalSimplex (n : ℕ) : U.sections (U.levelOpen n).hom _⦋n⦌ :=
  ⟨𝟙 _, Category.id_comp _⟩

variable {n : ℕ} {V W : X.Etale}

/-- Regard a section as an arrow of the small étale site. -/
def sectionArrow (x : U.sections V.hom _⦋n⦌) : V ⟶ U.levelOpen n :=
  MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤) (A := V) (B := U.levelOpen n)
    x.val x.property

/-- Restriction of the universal simplex recovers the original section. -/
theorem restrict_universalSimplex (x : U.sections V.hom _⦋n⦌) :
    (U.sectionPresheaf.map (U.sectionArrow x).op).app _ (U.universalSimplex n) = x :=
  Subtype.ext (Category.comp_id _)

variable {R} {F : X.Etaleᵒᵖ ⥤ Ab.{u + 1}}

/-- Extend a morphism on the universal simplex by restriction and linearity. -/
def chainLift (g : R ⟶ F.obj (op (U.levelOpen n))) : U.chainTerm R n ⟶ F where
  app V := Sigma.desc fun x : U.sections V.unop.hom _⦋n⦌ ↦ g ≫ F.map (U.sectionArrow x).op
  naturality {V W} f := by
    apply SSet.chainComplex_hom_ext
    intro x
    change _ ≫ (SSet.chainComplexMap (U.sectionPresheaf.map f) R).f n ≫ _ = _
    rw [SSet.ι_chainComplexMap_f_assoc]
    unfold SSet.ιChainComplex
    erw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.assoc, ← F.map_comp]
    rfl

/-- Maps from chains are determined by the image of the identity simplex. -/
def chainHomEquiv (R : Ab.{u + 1}) (n : ℕ) (F : X.Etaleᵒᵖ ⥤ Ab.{u + 1}) :
    (U.chainTerm R n ⟶ F) ≃ (R ⟶ F.obj (op (U.levelOpen n))) where
  toFun f := (U.sections (U.levelOpen n).hom).ιChainComplex (U.universalSimplex n) ≫ f.app _
  invFun g := U.chainLift g
  left_inv f := by
    apply NatTrans.ext
    funext V
    apply SSet.chainComplex_hom_ext
    intro x
    change Sigma.ι _ _ ≫ Sigma.desc _ = _
    erw [Sigma.ι_comp_desc, Category.assoc, ← f.naturality]
    change _ ≫ (SSet.chainComplexMap (U.sectionPresheaf.map (U.sectionArrow x).op) R).f n ≫ _ = _
    erw [SSet.ι_chainComplexMap_f_assoc, restrict_universalSimplex]
  right_inv g := by
    change Sigma.ι _ _ ≫ Sigma.desc _ = _
    erw [Sigma.ι_comp_desc, show U.sectionArrow (U.universalSimplex n) = 𝟙 _ from rfl,
      op_id, F.map_id, Category.comp_id]

end EtaleHomotopy.EtaleDiagram
