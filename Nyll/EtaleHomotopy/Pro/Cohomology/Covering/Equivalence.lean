/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.BaseChange
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Simplicial

/-!
# Integral homology equivalences with coverings

We use the property that a map induces an integral homology equivalence
after pullback to every simplicial covering of its target. It is stable
under composition. For an object of a slice the property can be applied
to the canonical base change functor.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace EtaleHomotopy.CartesianCover

open Excision

variable {X Y Z A : SSet.{u}}

/-- A map inducing an integral homology equivalence over every cartesian covering. -/
def IntegralEquivalence (f : X ⟶ Y) : Prop :=
  ∀ ⦃A P : SSet.{u}⦄ ⦃p : A ⟶ Y⦄, CartesianCover p →
    ∀ ⦃i : P ⟶ A⦄ ⦃q : P ⟶ X⦄, IsPullback i q p f → QuasiIso (integralChains.map i)

namespace IntegralEquivalence

variable {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Any simplicial isomorphism induces such an equivalence. -/
theorem of_isIso (f : X ⟶ Y) [IsIso f] : IntegralEquivalence f := by
  intro A P p _ i q sq
  have : IsIso i := sq.isIso_fst_of_isIso
  infer_instance

/-- A quasi-isomorphism obtained with one pullback holds for any other choice. -/
theorem change_pullback {P Q : SSet.{u}} {p : A ⟶ Y}
    {i : P ⟶ A} {q : P ⟶ X} {j : Q ⟶ A} {r : Q ⟶ X}
    (s : IsPullback i q p f) (s' : IsPullback j r p f)
    (hi : QuasiIso (integralChains.map i)) : QuasiIso (integralChains.map j) := by
  rw [← s'.isoPullback_hom_fst, ← s.isoPullback_inv_fst, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The property is closed under composition. -/
theorem comp (hf : IntegralEquivalence f) (hg : IntegralEquivalence g) :
    IntegralEquivalence (f ≫ g) := by
  intro A P p hp i q sq
  have s := IsPullback.of_hasPullback p g
  have t := IsPullback.of_hasPullback (pullback.snd p g) f
  have := hg hp s
  have := hf (hp.pullback_cover s) t
  refine change_pullback (t.paste_horiz s) sq ?_
  rw [Functor.map_comp]
  infer_instance

/-- Apply the property to a map over an arbitrary fixed base. -/
theorem baseChange_map {B : SSet.{u}} {p : A ⟶ B} (hp : CartesianCover p)
    {U V : Over B} (a : U ⟶ V) (h : IntegralEquivalence a.left) :
    QuasiIso (integralChains.map ((baseChange p).map a)) :=
  h (hp.projection_cover V) (projection_cartesian p a)

end IntegralEquivalence

end EtaleHomotopy.CartesianCover
