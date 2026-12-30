/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.BasePointChangeEquivalence

/-!
# The geometric Frobenius element via the residue field

We record the path used in the definition of the geometric Frobenius
family and write the group element as the image, along this path, of
the inverse of the arithmetic Frobenius of the residue field.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Stacks.Frobenius Stacks.EtaleCohomology

namespace EtaleCohomology.Families

variable {k : Type u} [Field k] [Finite k] {Y : Scheme.{u}} [ConnectedSpace Y]
    (a : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] (x : GeometricPoint Y)
    (c : closedPoints Y)

/-- The path in the definition of the Frobenius family, oriented from
the base point to the geometric point over the closed point. -/
def closedPointPath : finiteEtaleFiberFunctor x ≅
    finiteEtaleFiberFunctor (geometricPointAt Y c.val) :=
  (nonempty_finiteEtaleFiberFunctorIso Y (geometricPointAt Y c.val) x).some.symm

/-- Transporting the inverse of the arithmetic element gives the
geometric Frobenius element used by the weight theorem. -/
theorem geometricFrobeniusFamily_eq [I : Fintype (Y.residueField c.val)] :
    let K := AlgebraicClosure (Y.residueField c.val)
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (Y.residueField c.val) K
    geometricFrobeniusFamily a x c =
      etaleFundamentalGroupBasePointHom (closedPointPath x c)
        (etaleFundamentalGroupMap (Y.fromSpecResidueField c.val)
          (algebraicClosureGeometricPoint (Y.residueField c.val) K)
          (galoisEquivEtaleFundamentalGroup (Y.residueField c.val) K K σ.symm)) := by
  let J : Fintype (Y.residueField c.val) :=
    @Fintype.ofFinite _ (finite_residueField a c.val c.property)
  rw [Subsingleton.elim I J]
  intro K σ
  change geometricFrobeniusFamily a x c =
    etaleFundamentalGroupBasePointHom (closedPointPath x c)
      (etaleFundamentalGroupMap (Y.fromSpecResidueField c.val)
        (algebraicClosureGeometricPoint (Y.residueField c.val) K)
        (galoisEquivEtaleFundamentalGroup (Y.residueField c.val) K K σ⁻¹))
  rw [map_inv, map_inv]
  exact (map_inv (etaleFundamentalGroupBasePointHom (closedPointPath x c))
    (etaleFundamentalGroupMap (Y.fromSpecResidueField c.val)
      (algebraicClosureGeometricPoint (Y.residueField c.val) K)
      (galoisEquivEtaleFundamentalGroup (Y.residueField c.val) K K σ))).symm

end EtaleCohomology.Families
