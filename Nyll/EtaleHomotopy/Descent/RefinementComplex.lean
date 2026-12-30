/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Quotient

/-!
# Connecting maps on a quotient category of refinements

Cochains generally depend on the chosen representative of a refinement.
It suffices that the induced maps on cohomology respect the relation.
The connecting maps in the resulting diagrams are natural because the
connecting maps of complexes commute with each individual refinement.
This construction also works with simplicial base schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace EtaleHomotopy

open HomologicalComplex

/-- A coefficientwise exact diagram of cochains whose cohomology is
invariant under the specified relation on refinement maps. -/
structure RefinementComplex {I : Type*} [SmallCategory I] (r : HomRel I)
    (A : Type*) [Category* A] [Abelian A] (B : Type*) [Category* B] [Abelian B] where
  /-- Cochain complexes of sections, functorial before passage to the quotient. -/
  functor : A ⥤ Iᵒᵖ ⥤ CochainComplex B ℕ
  /-- Addition of coefficient maps is preserved. -/
  [additive : functor.Additive]
  /-- Each individual cochain complex depends exactly on the coefficients. -/
  exact : ∀ {S : ShortComplex A}, S.ShortExact → ∀ i : Iᵒᵖ,
    (S.map (functor ⋙ (evaluation _ _).obj i)).ShortExact
  /-- The induced maps on cohomology agree for related refinements. -/
  invariant : ∀ (F : A) (n : ℕ) {U V : I} (f g : U ⟶ V), r f g →
    homologyMap ((functor.obj F).map f.op) n = homologyMap ((functor.obj F).map g.op) n

namespace RefinementComplex

attribute [instance] additive

variable {I : Type*} [SmallCategory I] {r : HomRel I}
  {A : Type*} [Category* A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
  (K : RefinementComplex r A B) (n : ℕ)

/-- Cohomology descends to the quotient of the refinement category. -/
def cohomology (F : A) : (CategoryTheory.Quotient r)ᵒᵖ ⥤ B :=
  (CategoryTheory.Quotient.lift r
    (K.functor.obj F ⋙ homologyFunctor _ _ n).rightOp
    (fun _ _ f g h ↦ congrArg Quiver.Hom.op (K.invariant F n f g h))).leftOp

/-- Change of coefficients after passage to the quotient. -/
def cohomologyMap {F G : A} (f : F ⟶ G) : K.cohomology n F ⟶ K.cohomology n G :=
  (CategoryTheory.Quotient.natTransLift r
    (F := (K.cohomology n G).rightOp) (G := (K.cohomology n F).rightOp)
    (Functor.whiskerRight (K.functor.map f) (homologyFunctor _ _ n)).rightOp).leftOp

/-- The descended cohomology functor. -/
def cohomologyFunctor : A ⥤ (CategoryTheory.Quotient r)ᵒᵖ ⥤ B where
  obj := K.cohomology n
  map := K.cohomologyMap n
  map_id F := by
    apply NatTrans.ext
    funext U
    change homologyMap ((K.functor.map (𝟙 F)).app (op U.unop.as)) n = 𝟙 _
    rw [K.functor.map_id, NatTrans.id_app, homologyMap_id]
  map_comp f g := by
    apply NatTrans.ext
    funext U
    change homologyMap ((K.functor.map (f ≫ g)).app (op U.unop.as)) n = _
    rw [K.functor.map_comp, NatTrans.comp_app, homologyMap_comp]
    rfl

instance : (K.cohomologyFunctor n).Additive where
  map_add {F G} f g := by
    apply NatTrans.ext
    funext U
    change homologyMap ((K.functor.map (f + g)).app (op U.unop.as)) n = _
    rw [K.functor.map_add, NatTrans.app_add, homologyMap_add]
    rfl

variable {S T : ShortComplex A}

/-- The connecting homomorphism of the section complexes is independent
of representatives in the refinement category. -/
def δ (hS : S.ShortExact) : (K.cohomologyFunctor n).obj S.X₃ ⟶
    (K.cohomologyFunctor (n + 1)).obj S.X₁ where
  app U := (K.exact hS (op U.unop.as)).δ n (n + 1) rfl
  naturality U V f := by
    obtain ⟨φ, hφ⟩ := (CategoryTheory.Quotient.functor r).map_surjective
      (X := V.unop.as) (Y := U.unop.as) f.unop
    have e : f = ((CategoryTheory.Quotient.functor r).map φ).op := Quiver.Hom.unop_inj hφ.symm
    rw [e]
    exact (HomologySequence.δ_naturality
      (S.mapNatTrans (Functor.whiskerLeft K.functor ((evaluation _ _).map φ.op)))
      (K.exact hS (op U.unop.as)) (K.exact hS (op V.unop.as)) n (n + 1) rfl).symm

/-- The connecting morphism is natural in the short exact sequence. -/
@[reassoc]
theorem δ_naturality (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) :
    (K.cohomologyFunctor n).map φ.τ₃ ≫ K.δ n hT =
      K.δ n hS ≫ (K.cohomologyFunctor (n + 1)).map φ.τ₁ := by
  apply NatTrans.ext
  funext U
  exact (HomologySequence.δ_naturality
    ((K.functor ⋙ (evaluation _ _).obj (op U.unop.as)).mapShortComplex.map φ)
    (K.exact hS (op U.unop.as)) (K.exact hT (op U.unop.as)) n (n + 1) rfl).symm

end RefinementComplex

end EtaleHomotopy
