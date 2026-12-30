/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Algebraize
public import Nyll.EtaleFundamentalGroups.GaloisCategories.EquivalenceFunctoriality

/-!
# From scheme comparison to the comparison for a diagram

If the individual tests satisfy comparison, no additional effectivity
statement about the total diagram is necessary. The equivalence respects
each choice of geometric base point.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {P : D ⥤ Cat.{u, u}}
  {Ω : Type u} [Field Ω]

namespace Transport

open Diagram CategoryTheory.PreGaloisCategory

variable (T : Transport r P Ω) [∀ d, (T.realize d).IsEquivalence]

/-- The chosen identifications with the original system glue on the nose as
a morphism of systems. -/
def recover (L : Systems P) : T.coverFunctor.obj (T.algebraize L) ≅ L := by
  refine (locallyConstant P).isoMk (NatIso.ofComponents
    (fun x : Grothendieck P => (T.identify L x.base).app x.fiber) ?_)
  intro x y p
  change ((T.cross p.base (A := T.model L x.base) (B := T.model L y.base)
        (T.arrow L p.base) (T.arrow_over L p.base)).app x.fiber ≫
      ((T.realize y.base).obj (T.model L y.base)).map p.fiber) ≫
        (T.identify L y.base).hom.app y.fiber =
    (T.identify L x.base).hom.app x.fiber ≫ L.obj.map p
  have h : L.obj.map p = L.obj.map (step (P := P) p.base x.fiber) ≫
      (chart L.obj y.base).map p.fiber :=
    (congrArg L.obj.map (decompose p)).trans (L.obj.map_comp _ _)
  rw [arrow_cross, Category.assoc, (T.identify L y.base).hom.naturality p.fiber,
    ← Category.assoc, relabel_naturality, Category.assoc]
  exact congrArg ((T.identify L x.base).hom.app x.fiber ≫ ·) h.symm

instance coverFunctor_essSurj : T.coverFunctor.EssSurj :=
  ⟨fun L => ⟨T.algebraize L, ⟨T.recover L⟩⟩⟩

instance coverFunctor_equivalence : T.coverFunctor.IsEquivalence where
  faithful := inferInstance
  full := inferInstance
  essSurj := inferInstance

/-- Comparison of profinite groups, including the topology of pointwise
convergence on the finite fibers. -/
def fiberGroup (d : D) (x : P.obj d) :
    Aut (Cover.fiber r d (T.point d x)) ≃ₜ* Aut (evaluate P ⟨d, x⟩) :=
  (autEquivOfCompIsoOfEquivalence T.coverFunctor (eqToIso (T.evaluation_eq d x))).symm

end Transport

end Nyll.ModuliOfCurves.Comparison
