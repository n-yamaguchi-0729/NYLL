/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.MappingClass.LocalSystems

/-!
# Monodromy of loops on the quotient

The computation of the profinite group is compatible with the map from
ordinary loops, including loops with a nontrivial stabilizer element.
The group of components on the right has the discrete topology.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Orbifold

open CategoryTheory LocalClassFieldTheory
open scoped FintypeCatDiscrete PreGaloisCategory

universe u v w

variable {C : Type v} [Category.{w} C] {G : Type u} [Group G]

/-- Path transport around a based loop acts on all finite local systems. -/
def monodromy (x : C) : Aut x →* Aut (fiber.{u} x) :=
  (evaluation C FintypeCat.{u}).mapAut x

variable [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  (p : C ⥤ SingleObj G) [p.IsEquivalence] (x : C)

theorem profiniteGroup_monodromy (a : Aut (x)) :
    profiniteGroup p x (monodromy.{u} x a) =
      topologicalProfiniteCompletionMap G (loops p x a) := by
  let e := FiniteContinuousAction.profiniteCompletionEquivAutForget G
  apply e.injective
  change e (e.symm _) = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  rw [show e = FiniteContinuousAction.profiniteCompletionEquivAutForget G from rfl,
    FiniteContinuousAction.profiniteCompletionEquivAutForget_apply_completionMap]
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext A
  apply ConcreteCategory.hom_ext
  intro i
  rfl

include p in
/-- Topological loops have dense image in the automorphism group. -/
theorem monodromy_dense : DenseRange (monodromy.{u} x) := by
  have h := (profiniteGroup p x).symm.surjective.denseRange.comp
    (topologicalProfiniteCompletionMap_denseRange G) (profiniteGroup p x).symm.continuous
  have e : monodromy.{u} x =
      MonoidHom.comp (profiniteGroup p x).symm.toMonoidHom
        ((topologicalProfiniteCompletionMap G).toMonoidHom.comp
          (loops p x).toMonoidHom) := by
    ext a : 1
    exact ((profiniteGroup p x).symm_apply_eq.mpr (profiniteGroup_monodromy p x a).symm).symm
  rw [e]
  change DenseRange (((profiniteGroup p x).symm ∘ topologicalProfiniteCompletionMap G) ∘
    loops p x)
  unfold DenseRange at *
  rwa [Set.range_comp, (loops p x).surjective.range_eq, Set.image_univ]

/-- In the discrete case, the class of a loop is exactly the change of marking
it carries, with no freeness condition on the action. -/
theorem loops_projection (G : Type u) [Group G] (T : Type v) [TopologicalSpace T]
    [MulAction G T] [ContinuousConstSMul G T] [SimplyConnectedSpace T] (x : T)
    (f : Aut (point G T x)) :
    loops (projection G T) (point G T x) f = (arrow G T x x f.asIso.hom).1 := rfl

end Nyll.ModuliOfCurves.Orbifold
