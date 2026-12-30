/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Nyll.EtaleFundamentalGroups.ContinuousActions.FiniteLimitsAndColimits
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.Topology.Category.FinTopCat
public import Nyll.ProCGroups.Completion.Topological
public import Nyll.ProCGroups.Completion.TopologicalBasic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategories.ProfiniteCompletion

/-!
# The profinite completion of a topological group

Stacks Tag `0BMU` gives the universal property for the set-valued forgetful
functor. Postcomposition with the fully faithful inclusion of finite sets
identifies the two automorphism groups. We compare the resulting universal
property with the concrete inverse limit of finite quotients.
-/

@[expose] public section

universe u v

noncomputable section

open CategoryTheory Topology
open scoped FintypeCatDiscrete PreGaloisCategory

namespace CategoryTheory

namespace FiniteContinuousAction

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [local instance] ContAction.finiteCarrierMulAction ContAction.finiteCarrierContinuousSMul

/-- Morphisms of finite continuous actions commute with the carrier actions. -/
local instance naturalSMul :
    PreGaloisCategory.IsNaturalSMul
      (forget₂ (ContAction FintypeCat.{u} G) FintypeCat) G where
  naturality g {X Y} f x := by
    change
      ConcreteCategory.hom (InducedCategory.Hom.hom f).hom
          (ConcreteCategory.hom (X.obj.ρ g).asHom x) =
        ConcreteCategory.hom (Y.obj.ρ g).asHom
          (ConcreteCategory.hom (InducedCategory.Hom.hom f).hom x)
    simpa only [FintypeCat.comp_apply] using
      ConcreteCategory.congr_hom ((InducedCategory.Hom.hom f).comm g) x

/-- Passing from finite sets to their underlying types preserves all
automorphisms, their topology, and the canonical action. -/
private theorem exists_forgetComparison :
    let _ : TopologicalSpace (Aut (forget (ContAction FintypeCat.{u} G))) :=
      functorAutomorphismTopology _
    ∃ e : Aut (forget₂ (ContAction FintypeCat.{u} G) FintypeCat) ≃ₜ*
        Aut (forget (ContAction FintypeCat.{u} G)),
      ∀ g : G, e (PreGaloisCategory.toAut
        (forget₂ (ContAction FintypeCat.{u} G) FintypeCat) G g) = actionOnForget G g := by
  let F := forget₂ (ContAction FintypeCat.{u} G) FintypeCat
  let U := forget (ContAction FintypeCat.{u} G)
  let : TopologicalSpace (Aut U) := functorAutomorphismTopology U
  let W := (Functor.whiskeringRight (ContAction FintypeCat.{u} G)
    FintypeCat.{u} (Type u)).obj (forget FintypeCat)
  let e : Aut F ≃* Aut U :=
    (Functor.FullyFaithful.ofFullyFaithful W).autMulEquivOfFullyFaithful F
  have he : Continuous e := by
    apply continuous_induced_rng.mpr
    change Continuous ((componentEmbedding U) ∘ e)
    apply continuous_pi_iff.mpr
    intro X
    let : TopologicalSpace (U.obj X) := ⊥
    let : DiscreteTopology (U.obj X) := ⟨rfl⟩
    let : TopologicalSpace (Equiv.Perm (U.obj X)) := autTopology
    let c : Aut (F.obj X) → Equiv.Perm (U.obj X) :=
      fun a => ((forget FintypeCat).mapAut (F.obj X) a).asIso.toEquiv
    exact (continuous_of_discreteTopology (f := c)).comp
      ((continuous_apply X).comp (PreGaloisCategory.autEmbedding_isClosedEmbedding F).continuous)
  have : T2Space (Aut U) := (profiniteCompletionEquiv_forgetAut.{u, u} G).1.2.1
  refine ⟨{ toMulEquiv := e
            continuous_toFun := he
            continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
              (f := e.toEquiv) he }, ?_⟩
  intro g
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.ext_apply
  intro x
  rfl

/-- The canonical action homomorphism is continuous in the automorphism topology. -/
theorem canonicalHom_continuous :
    Continuous
      (PreGaloisCategory.toAut
        (forget₂ (ContAction FintypeCat.{u} G) FintypeCat) G) := by
  let : TopologicalSpace (Aut (forget (ContAction FintypeCat.{u} G))) :=
    functorAutomorphismTopology _
  obtain ⟨e, he⟩ := exists_forgetComparison G
  apply (e.symm.continuous.comp (continuous_actionOnForget G)).congr
  intro g
  exact (congrArg e.symm (he g).symm).trans (e.symm_apply_apply _)

/-- The continuous homomorphism induced by the original finite actions. -/
def canonicalContinuousHom :
    G →ₜ*
      Aut (forget₂ (ContAction FintypeCat.{u} G) FintypeCat) where
  toMonoidHom :=
    PreGaloisCategory.toAut
      (forget₂ (ContAction FintypeCat.{u} G) FintypeCat) G
  continuous_toFun := canonicalHom_continuous G

/-- The profinite automorphism group of the finite-action forgetful functor. -/
noncomputable def automorphismProfiniteGroup : ProfiniteGrp.{u + 1} :=
  ProfiniteGrp.of
    (Aut (forget₂ (ContAction FintypeCat.{u} G) FintypeCat))

open LocalClassFieldTheory in
private theorem canonicalLift_bijective :
    Function.Bijective
      (topologicalProfiniteCompletionLift
        (automorphismProfiniteGroup G) (canonicalContinuousHom G)) := by
  let F := forget₂ (ContAction FintypeCat.{u} G) FintypeCat
  let U := forget (ContAction FintypeCat.{u} G)
  let : TopologicalSpace (Aut U) := functorAutomorphismTopology U
  let : IsTopologicalGroup (Aut U) := functorAutomorphismIsTopologicalGroup U
  obtain ⟨e, he⟩ := exists_forgetComparison G
  let E : Aut F →ₜ* Aut U := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  let P := TopologicalProfiniteCompletion G
  let ι := topologicalProfiniteCompletionMap G
  let L := topologicalProfiniteCompletionLift (automorphismProfiniteGroup G)
    (canonicalContinuousHom G)
  let j := E.comp L
  have hj (g : G) : j (ι g) = canonicalHom G g := by
    change E (L (ι g)) = _
    rw [show L (ι g) = canonicalContinuousHom G g from
      topologicalProfiniteCompletionLift_map _ _ g]
    exact he g
  obtain ⟨r, hr⟩ := ((profiniteCompletionEquiv_forgetAut.{u, u} G).2 P
    ⟨inferInstance, inferInstance, inferInstance⟩).surjective ι
  have hr' (g : G) : r (canonicalHom G g) = ι g :=
    congrArg (fun f : G →ₜ* P => f g) hr
  have hleft : r.comp j = ContinuousMonoidHom.id P := by
    refine (topologicalProfiniteCompletionLift_unique P ι (r.comp j) ?_).trans
      (topologicalProfiniteCompletionLift_unique P ι (ContinuousMonoidHom.id P) rfl).symm
    apply ContinuousMonoidHom.ext
    intro g
    exact (congrArg r (hj g)).trans (hr' g)
  have h := profiniteCompletionEquiv_forgetAut.{u, u + 1} G
  have hright : j.comp r = ContinuousMonoidHom.id (Aut U) := by
    apply (h.2 (Aut U) h.1).injective
    apply ContinuousMonoidHom.ext
    intro g
    exact (congrArg j (hr' g)).trans (hj g)
  constructor
  · intro x y hxy
    have hx (z : P) : r (j z) = z := congrArg (fun f : P →ₜ* P => f z) hleft
    exact (hx x).symm.trans ((congrArg (fun a => r (E a)) hxy).trans (hx y))
  · intro a
    refine ⟨r (E a), e.injective ?_⟩
    exact congrArg (fun f : Aut U →ₜ* Aut U => f (E a)) hright

/-- The canonical lift is injective by the uniqueness of completion. -/
theorem canonicalLift_injective :
    Function.Injective
      (LocalClassFieldTheory.topologicalProfiniteCompletionLift
        (automorphismProfiniteGroup G) (canonicalContinuousHom G)) :=
  (canonicalLift_bijective G).injective

/-- The canonical lift reaches every automorphism of the forgetful functor. -/
theorem canonicalLift_surjective :
    Function.Surjective
      (LocalClassFieldTheory.topologicalProfiniteCompletionLift
        (automorphismProfiniteGroup G) (canonicalContinuousHom G)) :=
  (canonicalLift_bijective G).surjective

/-- The automorphism group of the forgetful functor on finite continuous
`G`-sets is canonically the profinite completion of `G`. -/
@[stacks 0BMU]
noncomputable def profiniteCompletionEquivAutForget :
    LocalClassFieldTheory.TopologicalProfiniteCompletion G ≃ₜ*
      Aut (forget₂ (ContAction FintypeCat.{u} G) FintypeCat) := by
  let lift :=
    LocalClassFieldTheory.topologicalProfiniteCompletionLift
      (automorphismProfiniteGroup G)
      (canonicalContinuousHom G)
  have hliftSurjective : Function.Surjective lift :=
    canonicalLift_surjective G
  have hliftInjective : Function.Injective lift :=
    canonicalLift_injective G
  let e :=
    MulEquiv.ofBijective lift.toMonoidHom
      ⟨hliftInjective, hliftSurjective⟩
  exact
    { toMulEquiv := e
      continuous_toFun := lift.continuous_toFun
      continuous_invFun :=
        Continuous.continuous_symm_of_equiv_compact_to_t2
          (f := e.toEquiv) lift.continuous_toFun }

@[simp]
theorem profiniteCompletionEquivAutForget_apply_completionMap
    (g : G) :
    profiniteCompletionEquivAutForget G
        (LocalClassFieldTheory.topologicalProfiniteCompletionMap G g) =
      PreGaloisCategory.toAut
        (forget₂ (ContAction FintypeCat.{u} G) FintypeCat) G g := by
  change
    LocalClassFieldTheory.topologicalProfiniteCompletionLift
        (automorphismProfiniteGroup G) (canonicalContinuousHom G)
        (LocalClassFieldTheory.topologicalProfiniteCompletionMap G g) =
      canonicalContinuousHom G g
  exact LocalClassFieldTheory.topologicalProfiniteCompletionLift_map
    (automorphismProfiniteGroup G)
    (canonicalContinuousHom G) g

end FiniteContinuousAction

end CategoryTheory
