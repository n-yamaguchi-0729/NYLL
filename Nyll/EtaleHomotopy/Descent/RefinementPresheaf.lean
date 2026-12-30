/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementDelta
public import Nyll.EtaleHomotopy.Descent.RefinementColimit

/-!
# Hypercover cohomology as a δ-functor on presheaves

At each fixed hypercover the cochain groups are evaluations, which
preserve exact sequences of presheaves. Applying the long exact sequence
and then the filtered colimit gives the presheaf form of the functor
in Friedlander's Theorem 3.8.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

namespace Hypercover

variable (X : Scheme.{u}) (A : Type*) [Category* A] [Abelian A]

instance : (sectionCochainsFunctor X A).Additive where
  map_add {F G} f g := by
    apply NatTrans.ext
    funext U
    apply HomologicalComplex.Hom.ext
    funext n
    rfl

/-- The alternating complexes of presheaf sections with their exactness
and homotopy invariance. -/
def presheafRefinementComplex :
    RefinementComplex (homotopyRel X) (X.Etaleᵒᵖ ⥤ A) A where
  functor := sectionCochainsFunctor X A
  exact hS U := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    hS.map_of_exact ((evaluation _ _).obj (op (U.unop.levelOpen n)))
  invariant F n {_ _} f g h := h.elim fun H ↦
    (sectionCochainsHomotopy F (φ := f) (ψ := g) H).homologyMap_eq n

end Hypercover

variable (X : Scheme.{u})

/-- The presheaf δ-functor obtained by taking the filtered colimit of
cohomology of hypercovers up to homotopy. -/
def hypercoverPresheafDelta : DeltaFunctor (X.Etaleᵒᵖ ⥤ Ab.{u + 1}) Ab.{u + 1} :=
  (Hypercover.presheafRefinementComplex X Ab.{u + 1}).colimitDelta

/-- The underlying functors agree with the cohomology of the original
diagram of homotopy classes. -/
theorem hypercoverPresheafDelta_functor (n : ℕ) :
    (hypercoverPresheafDelta X).functor n = HR.sectionCohomologyFunctor X Ab.{u + 1} n ⋙ colim :=
  rfl

/-- On sheaves the underlying functors recover hypercover cohomology. -/
theorem hypercoverPresheafDelta_restrict (n : ℕ) :
    sheafToPresheaf X.smallEtaleTopology Ab.{u + 1} ⋙ (hypercoverPresheafDelta X).functor n =
      hypercoverCohomology X n := rfl

end EtaleHomotopy
