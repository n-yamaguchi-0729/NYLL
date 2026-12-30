/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.FirstVertexComparison
public import Nyll.EtaleHomotopy.Pro.LocalSystem.FullyFaithful

/-!
# Classification of simplicial local systems

For an arbitrary simplicial set, monodromy gives an equivalence of
the category of local systems with the category of representations of
the fundamental groupoid. This formulation of the classification on
p. 48 of Friedlander, *Étale Homotopy of Simplicial Schemes*, is
independent of any base point or connectedness hypothesis.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A]

variable (X : SSet.{u}) (A : Type s) [Category.{v} A]

/-- The comparison with the original representation is natural. -/
noncomputable def monodromyCounit :
    ofMonodromyFunctor X A ⋙ monodromyFunctor X A ≅ 𝟭 _ :=
  NatIso.ofComponents monodromyOfMonodromyIso (fun {_ _} φ ↦ by
    refine NatTrans.ext (funext fun v ↦ ?_)
    obtain ⟨x, rfl⟩ := SSet.FundamentalGroupoid.mk_surjective v
    exact (φ.naturality (vertexPath x)).symm)

/-- The canonical identification with the system reconstructed from
the monodromy. -/
noncomputable def monodromyUnit :
    𝟭 (LocalSystem X A) ≅ monodromyFunctor X A ⋙ ofMonodromyFunctor X A :=
  ((fullyFaithfulMonodromy X A).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (monodromyFunctor X A) (monodromyCounit X A).symm)

/-- Local systems are exactly functors from the fundamental groupoid. -/
noncomputable def monodromyEquivalence : LocalSystem X A ≌ (X.FundamentalGroupoid ⥤ A) :=
  CategoryTheory.Equivalence.mk (monodromyFunctor X A) (ofMonodromyFunctor X A)
    (monodromyUnit X A) (monodromyCounit X A)

instance : (monodromyFunctor X A).IsEquivalence :=
  (monodromyEquivalence X A).isEquivalence_functor

instance : (ofMonodromyFunctor X A).IsEquivalence :=
  (monodromyEquivalence X A).isEquivalence_inverse

end EtaleHomotopy.LocalSystem
