/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.AffineExt
public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.WayOutPairing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Low-degree compact support vanishing by affine duality

The ordinary cohomology factor of the pairing initially lives on the
compactification. Fully faithful extension by zero identifies it with Ext
on the open scheme. Artin vanishing applies there, including for a nonconstant
dualizing sheaf. Only injectivity of the adjoint of the pairing is used.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections

namespace EtaleCohomology.Duality

variable {K : Type u} [Field K] [IsSepClosed K] {X U : Scheme.{u}}
    (v : U ⟶ X) [IsOpenImmersion v] (p : U ⟶ Spec (.of K))
    [LocallyOfFiniteType p] [IsAffine U] {d : ℕ} (hd : topologicalKrullDim U ≤ d)
    {N : ℕ} (hN : 0 < N)

include p hd hN

/-- The second factor of the compactly supported pairing vanishes in
degrees above the dimension of the affine open. -/
theorem subsingleton_ext_extensionByZero_of_isAffine
    (G : EtaleModules.{u, 0} (ZMod N) U) {i : ℕ} (hi : d < i) :
    Subsingleton (Ext.{u + 1}
      ((etaleModuleExtensionByZero.{u, 0} (ZMod N) v).obj
        (constantModuleSheaf (ZMod N) U.smallEtaleTopology))
      ((etaleModuleExtensionByZero.{u, 0} (ZMod N) v).obj G) i) := by
  have := subsingleton_ext_of_isAffine p hd hi hN G
  exact (Stacks.ExtAdjunction.mapExtAddHom_bijective
    (etaleModuleExtensionByZeroAdj.{u, 0} (ZMod N) v)
    (constantModuleSheaf (ZMod N) U.smallEtaleTopology) G i).surjective.subsingleton

/-- Artin vanishing and Yoneda duality give low-degree vanishing for
extension by zero on any compactification carrying the duality pairing. -/
theorem subsingleton_compactSupport_of_isDualityPerfect
    (G : EtaleModules.{u, 0} (ZMod N) U)
    (t : Ext.{u + 1} (constantModuleSheaf (ZMod N) X.smallEtaleTopology)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod N) v).obj G) (2 * d) →+ ZMod N)
    (hp : Ext.IsDualityPerfect (constantModuleSheaf (ZMod N) X.smallEtaleTopology)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod N) v).obj G) (2 * d) t
      ((etaleModuleExtensionByZero.{u, 0} (ZMod N) v).obj
        (constantModuleSheaf (ZMod N) U.smallEtaleTopology)))
    {a : ℕ} (ha : a < d) :
    Subsingleton (Ext.{u + 1} (constantModuleSheaf (ZMod N) X.smallEtaleTopology)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod N) v).obj
        (constantModuleSheaf (ZMod N) U.smallEtaleTopology)) a) := by
  have := subsingleton_ext_extensionByZero_of_isAffine v p hd hN G
    (i := 2 * d - a) (by omega)
  refine ⟨fun x y => (hp a (2 * d - a) (by omega)).injective ?_⟩
  apply AddMonoidHom.ext
  intro z
  rw [Subsingleton.elim z 0, map_zero, map_zero]

end EtaleCohomology.Duality
