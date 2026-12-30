/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.ChainStalk
public import Nyll.EtaleHomotopy.Hypercover.FiberChains
public import Nyll.EtaleHomotopy.Site.LevelCohomology

/-!
# Augmented chains and evaluation at a geometric point

The evaluation isomorphism commutes with the differential and with the
augmentation. No covering condition on the diagram is needed here.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : Scheme.{u}} (R : Ab.{u + 1})
  {K : Type u} [Field K] [IsSepClosed K] (p : Spec (.of K) ⟶ X)

local notation "Φ" => Scheme.pointSmallEtale p

/-- Evaluation of a constant germ on the small étale site. -/
def constantGermIso :
    (Φ).presheafFiber.obj ((Functor.const X.Etaleᵒᵖ).obj R) ≅ R := by
  let T := Scheme.Etale.mk (𝟙 X)
  let hT := isTerminalIdentity X
  letI : Unique ((Φ).fiber.obj T) := (Φ).uniqueFiberObj T hT
  let C := (Functor.const X.Etaleᵒᵖ).obj R
  refine ⟨(Φ).presheafFiberDesc (P := C) (fun _ _ ↦ 𝟙 R)
    (by intros; exact Category.id_comp _), (Φ).toPresheafFiber T default C, ?_, ?_⟩
  · apply (Φ).presheafFiber_hom_ext
    intro V v
    erw [GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc _ _ _,
      Category.id_comp, Category.comp_id]
    have e := (Φ).toPresheafFiber_w (hT.from V) v C
    change 𝟙 R ≫ _ = _ at e
    rw [Category.id_comp] at e
    exact (congrArg (fun t ↦ (Φ).toPresheafFiber T t C) (Subsingleton.elim _ _)).trans e.symm
  · exact (Φ).toPresheafFiber_presheafFiberDesc _ _ _ _

namespace EtaleDiagram

variable (U : EtaleDiagram X allDegrees)

/-- Each local vertex contributes its coefficient to the augmentation. -/
def chainε : U.chainTerm R 0 ⟶ (Functor.const _).obj R where
  app V := chainAugmentation (U.sections V.unop.hom) R
  naturality {V W} f := by
    erw [Category.comp_id]
    exact chainComplexMap_chainAugmentation _ _ (U.sectionPresheaf.map f)

/-- The alternating sums of restrictions to faces in the presheaf of chains. -/
def chainBoundary (n : ℕ) : U.chainTerm R (n + 1) ⟶ U.chainTerm R n :=
  Functor.whiskerLeft (U.sectionChains R) (HomologicalComplex.dNatTrans _ _ (n + 1) n)

@[reassoc]
theorem chainBoundary_ε : U.chainBoundary R 0 ≫ U.chainε R = 0 := by
  apply NatTrans.ext
  funext V
  exact d_chainAugmentation (U.sections V.unop.hom) R

@[reassoc]
theorem chainBoundary_comp (n : ℕ) : U.chainBoundary R (n + 1) ≫ U.chainBoundary R n = 0 := by
  apply NatTrans.ext
  funext V
  exact ((U.sectionChains R).obj V).d_comp_d _ _ _

/-- Passing from stalks to fibers respects augmentation. -/
@[reassoc]
theorem chainStalkIso_ε :
    (Φ).presheafFiber.map (U.chainε R) ≫ (constantGermIso R p).hom =
      (U.chainStalkIso R p 0).hom ≫ chainAugmentation (U.sections p) R := by
  apply (Φ).presheafFiber_hom_ext
  intro V v
  change _ = _ ≫ U.evaluateChains R p 0 ≫ _
  erw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    toFiber_evaluateChains_assoc, chainComplexMap_chainAugmentation]
  change _ ≫ _ ≫ (Φ).presheafFiberDesc _ _ = _
  erw [GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc _ _ _, Category.comp_id]
  rfl

/-- Passing from stalks to fibers respects the alternating differential. -/
@[reassoc]
theorem chainStalkIso_boundary (n : ℕ) :
    (Φ).presheafFiber.map (U.chainBoundary R n) ≫ (U.chainStalkIso R p n).hom =
      (U.chainStalkIso R p (n + 1)).hom ≫ ((U.sections p).chainComplex R).d (n + 1) n := by
  apply (Φ).presheafFiber_hom_ext
  intro V v
  change _ ≫ _ ≫ U.evaluateChains R p n = _ ≫ U.evaluateChains R p (n + 1) ≫ _
  erw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    toFiber_evaluateChains, toFiber_evaluateChains_assoc]
  exact ((SSet.chainComplexMap (U.evaluateSections p V v) R).comm (n + 1) n).symm

end EtaleDiagram

end EtaleHomotopy
