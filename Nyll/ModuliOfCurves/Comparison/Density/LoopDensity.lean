/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Density.Orbit
public import Nyll.ModuliOfCurves.Comparison.Groups
public import Nyll.ModuliOfCurves.Covers.GaloisCategory

/-!
# Density of the monodromy of a full diagram of algebraic covers
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete PreGaloisCategory

universe u v w s t

variable {D : Type w} [Category.{v} D] {P : D ⥤ Cat.{u, u}}
    {C : Type s} [Groupoid.{t} C] (L : Grothendieck P ⥤ C) [L.IsLocalization ⊤]

/-- Replacing a system by its extension along localization preserves
the value at a chosen point. -/
def extensionFiber (z : Grothendieck P) :
    (restrictPaths L).inv ⋙ Orbifold.fiber.{u} (L.obj z) ≅ evaluate P z :=
  NatIso.ofComponents
    (fun A => (evaluate P z).mapIso ((restrictPaths L).asEquivalence.counitIso.app A))
    (fun f => by
      let e := (restrictPaths L).asEquivalence.counitIso
      exact ((evaluate P z).map_comp _ _).symm.trans
        ((congrArg (evaluate P z).map (e.hom.naturality f)).trans ((evaluate P z).map_comp _ _)))

theorem extensionFiber_apply (z : Grothendieck P) (A : Systems P)
    (a : Aut (L.obj z)) (x : (evaluate P z).obj A) :
    (extensionFiber L z).inv.app A
      (((evaluationGroup L z).symm (Orbifold.monodromy.{u} _ a)).asIso.hom.app A x) =
    ((restrictPaths L).inv.obj A).map a.asIso.hom ((extensionFiber L z).inv.app A x) := by
  let b := (evaluationGroup L z).symm (Orbifold.monodromy.{u} _ a)
  let e := (restrictPaths L).asEquivalence.counitIso
  let W := (restrictPaths L).inv.obj A
  have hb : evaluationGroup L z b = Orbifold.monodromy.{u} _ a :=
    (evaluationGroup L z).apply_symm_apply _
  have he : b.asIso.hom.app ((restrictPaths L).obj W) = W.map a.asIso.hom :=
    congrArg (fun c : Aut (Orbifold.fiber.{u} (L.obj z)) => c.asIso.hom.app W) hb
  have h := b.asIso.hom.naturality_apply (e.inv.app A) x
  exact h.symm.trans (ConcreteCategory.congr_hom he _)

namespace Transport

variable {r : D ⥤ Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (T : Transport r P Ω) [T.coverFunctor.Full] (d : D) (x : P.obj d)

/-- Fullness of the realization suffices for density. No connectedness,
presentation by a single group, or essential surjectivity is required. -/
theorem loopMap_dense_of_full : DenseRange (T.loopMap L d x) := by
  let z : Grothendieck P := ⟨d, x⟩
  let H := T.coverFunctor ⋙ (restrictPaths L).inv
  let t : H ⋙ Orbifold.fiber.{u} (L.obj z) ≅ Cover.fiber r d (T.point d x) :=
    Functor.isoWhiskerLeft T.coverFunctor (extensionFiber L z)
  apply FiberAction.dense_of_full H (L.obj z) t
  intro a X u
  exact extensionFiber_apply L z (T.coverFunctor.obj X) a u

end Transport

end Nyll.ModuliOfCurves.Comparison
