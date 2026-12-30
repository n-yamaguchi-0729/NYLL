/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.SectionChains
public import Nyll.EtaleHomotopy.Site.StalkExact

/-!
# Stalks of chains on the small étale site

A simplex over a geometric point is represented on the étale neighborhood
given by the simplex itself. The identity section of this neighborhood
provides the inverse to evaluation of germs on the point.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram

variable {X : Scheme.{u}} (U : EtaleDiagram X allDegrees) (R : Ab.{u + 1})
  {K : Type u} [Field K] [IsSepClosed K] (p : Spec (.of K) ⟶ X)

local notation "Φ" => Scheme.pointSmallEtale p

/-- Evaluate sections in a pointed neighborhood at its distinguished point. -/
def evaluateSections (V : X.Etale) (v : (Φ).fiber.obj V) : U.sections V.hom ⟶ U.sections p :=
  U.restrictSections v.left (Over.w v)

@[reassoc]
theorem restrict_evaluateSections {V W : X.Etale} (f : V ⟶ W) (v : (Φ).fiber.obj V) :
    U.sectionPresheaf.map f.op ≫ U.evaluateSections p V v =
      U.evaluateSections p W ((Φ).fiber.map f v) := by
  apply NatTrans.ext
  funext n
  exact ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Category.assoc _ _ x.val).symm

/-- Evaluation of germs of chains on the fiber. -/
def evaluateChains (n : ℕ) :
    (Φ).presheafFiber.obj (U.chainTerm R n) ⟶ ((U.sections p).chainComplex R).X n :=
  (Φ).presheafFiberDesc (P := U.chainTerm R n)
    (fun V v ↦ (SSet.chainComplexMap (U.evaluateSections p V v) R).f n) (by
      intro V W f v
      refine Eq.trans ?_ (congrArg (fun t ↦ (SSet.chainComplexMap t R).f n)
        (U.restrict_evaluateSections p f v))
      change _ = (((SSet.chainComplexFunctor.{u} Ab.{u + 1}).obj R).map (_ ≫ _)).f n
      erw [Functor.map_comp]
      rfl)

@[reassoc]
theorem toFiber_evaluateChains (n : ℕ) (V : X.Etale) (v : (Φ).fiber.obj V) :
    (Φ).toPresheafFiber V v (U.chainTerm R n) ≫ U.evaluateChains R p n =
      (SSet.chainComplexMap (U.evaluateSections p V v) R).f n :=
  (Φ).toPresheafFiber_presheafFiberDesc _ _ _ _

/-- The germ of the identity of the étale object pointed by a simplex. -/
def simplexGerm {n : ℕ} (x : U.sections p _⦋n⦌) :
    R ⟶ (Φ).presheafFiber.obj (U.chainTerm R n) :=
  (U.sections (U.levelOpen n).hom).ιChainComplex (U.universalSimplex n) ≫
    (Φ).toPresheafFiber (U.levelOpen n) (Over.homMk x.val x.property) (U.chainTerm R n)

@[reassoc]
theorem simplexGerm_evaluateChains {n : ℕ} (x : U.sections p _⦋n⦌) :
    U.simplexGerm R p x ≫ U.evaluateChains R p n = (U.sections p).ιChainComplex x := by
  unfold simplexGerm
  erw [Category.assoc, toFiber_evaluateChains, SSet.ι_chainComplexMap_f]
  exact congrArg (U.sections p).ιChainComplex (Subtype.ext (Category.comp_id x.val))

theorem simplexGerm_eval {n : ℕ} (V : X.Etale) (v : (Φ).fiber.obj V)
    (x : U.sections V.hom _⦋n⦌) :
    U.simplexGerm R p ((U.evaluateSections p V v).app _ x) =
      (U.sections V.hom).ιChainComplex x ≫ (Φ).toPresheafFiber V v (U.chainTerm R n) := by
  have h := (Φ).toPresheafFiber_w (U.sectionArrow x) v (U.chainTerm R n)
  unfold simplexGerm
  change _ ≫ (Φ).toPresheafFiber _ ((Φ).fiber.map (U.sectionArrow x) v) (U.chainTerm R n) = _
  erw [← h]
  change _ ≫ (SSet.chainComplexMap (U.sectionPresheaf.map (U.sectionArrow x).op) R).f n ≫ _ = _
  erw [SSet.ι_chainComplexMap_f_assoc, restrict_universalSimplex]
  rfl

/-- The stalk of the chain presheaf consists of the chains on the geometric fiber. -/
def chainStalkIso (n : ℕ) :
    (Φ).presheafFiber.obj (U.chainTerm R n) ≅ ((U.sections p).chainComplex R).X n where
  hom := U.evaluateChains R p n
  inv := Sigma.desc fun x ↦ U.simplexGerm R p x
  hom_inv_id := by
    apply (Φ).presheafFiber_hom_ext
    intro V v
    erw [toFiber_evaluateChains_assoc, Category.comp_id]
    apply SSet.chainComplex_hom_ext
    intro x
    erw [SSet.ι_chainComplexMap_f_assoc]
    unfold SSet.ιChainComplex
    erw [Sigma.ι_comp_desc]
    exact U.simplexGerm_eval R p V v x
  inv_hom_id := by
    apply SSet.chainComplex_hom_ext
    intro x
    unfold SSet.ιChainComplex
    erw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    exact U.simplexGerm_evaluateChains R p x

end EtaleHomotopy.EtaleDiagram
