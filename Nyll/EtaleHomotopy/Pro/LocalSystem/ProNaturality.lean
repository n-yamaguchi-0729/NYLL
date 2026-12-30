/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.ProComponents
public import Nyll.EtaleHomotopy.Pro.Slices.Representatives

/-!
# Naturality in the local coefficient system

The pullback along a pro-morphism over a common base is a natural
transformation of cohomology functors on local systems on that base.
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe w t u

namespace EtaleHomotopy.ProSSet

variable {S : SSet.{u}} {X Y Z : Pro.{w, t} SSet.{u}} {i : X.I} {j : Y.I} {k : Z.I}
  {a : X.diagram.obj i ⟶ S} {b : Y.diagram.obj j ⟶ S} {c : Z.diagram.obj k ⟶ S}

variable (n : ℕ) {L M : LocalSystem S AddCommGrpCat.{u}}

/-- Change of coefficients on the slice over the common base. -/
noncomputable def sliceCoefficientsMap (φ : L ⟶ M) :
    sliceCoefficients.{w} n L ⟶ sliceCoefficients.{w} n M :=
  Functor.whiskerRight ((LocalSystem.overCohomology _ _ n).map φ)
    AddCommGrpCat.uliftFunctor.{w}

/-- Changing coefficients on cohomology commutes with the map from a
selected stage. -/
theorem localCohomologyι_change (a : X.diagram.obj i ⟶ S) (u : Over i) (φ : L ⟶ M) :
    localCohomologyι X i n (L.pullback a) u.hom ≫
        (localCohomology X i n).map ((LocalSystem.pullbackFunctor _ a).map φ) =
      (sliceCoefficientsMap.{max w t} n φ).app (op ((Pro.Slice.overStage X a).diagram.obj u)) ≫
        localCohomologyι X i n (M.pullback a) u.hom :=
  colimit.ι_map ((localCohomologyDiagram X i n).map
    ((LocalSystem.pullbackFunctor _ a).map φ)) (op u)

private theorem commute {C : Type*} [Category* C] {P Q R S A B D E : C}
    {x : P ⟶ A} {y : Q ⟶ B} {z : R ⟶ D} {w : S ⟶ E}
    {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S} {d : R ⟶ S}
    {a' : A ⟶ B} {b' : A ⟶ D} {c' : B ⟶ E} {d' : D ⟶ E}
    (ha : x ≫ a' = a ≫ y) (hb : x ≫ b' = b ≫ z)
    (hc : y ≫ c' = c ≫ w) (hd : z ≫ d' = d ≫ w) (h : a ≫ c = b ≫ d) :
    x ≫ a' ≫ c' = x ≫ b' ≫ d' := by
  rw [← Category.assoc, ha, Category.assoc, hc, ← Category.assoc x, hb, Category.assoc,
    hd, ← Category.assoc, h, Category.assoc]

/-- Pullback on continuous cohomology over the base is natural in the
coefficient system on the base. -/
noncomputable def localCohomologyPullbackNat (f : X ⟶ Y)
    (h : f.pull (Y.stage j b) = X.stage i a) :
    LocalSystem.pullbackFunctor AddCommGrpCat.{u} b ⋙ localCohomology Y j n ⟶
      LocalSystem.pullbackFunctor AddCommGrpCat.{u} a ⋙ localCohomology X i n where
  app L := localCohomologyPullback n L f h
  naturality {L M} φ := by
    refine localCohomology_ext Y j n (L.pullback b) fun k v ↦ ?_
    obtain ⟨u, l, hl⟩ := Pro.Slice.exists_over_stage f h (Over.mk v)
    exact commute (localCohomologyι_change n b (Over.mk v) φ)
      (localCohomologyι_pullback n L f h l hl) (localCohomologyι_pullback n M f h l hl)
      (localCohomologyι_change n a u φ) ((sliceCoefficientsMap.{max w t} n φ).naturality l.op).symm

end EtaleHomotopy.ProSSet
