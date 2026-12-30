/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Type
public import Nyll.EtaleHomotopy.Fibration.PointedTypeFunctor
public import Nyll.EtaleHomotopy.Finiteness.FiniteLimits

/-!
# Functoriality of the noetherian pointed type

Every bidegree of a pullback is a fiber product of noetherian schemes
along an étale map. Noetherian hypercovers are thus closed under base
change between levelwise noetherian simplicial schemes. Restriction from
all hypercovers to noetherian ones is natural in pointed base maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y Z : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {y : T ⟶ Y _⦋0⦌} {z : T ⟶ Z _⦋0⦌}
  {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Pullback along simplicial maps preserves noetherian hypercovers. -/
theorem SimplicialHypercover.Noetherian.pullbackAlong
    (hb : NoetherianLevels X) (hc : NoetherianLevels Y) (f : X ⟶ Y)
    {V : SimplicialHypercover Y} (hv : V.Noetherian) :
    (SimplicialHypercover.pullbackAlong f V).Noetherian := by
  intro s n
  have := hb s
  have := hc s
  have := hv s n
  exact isNoetherian_pullback (f.app s) ((V.row s).π n trivial)

namespace PointedNHR

variable (t : T) (hb : NoetherianLevels X) (hc : NoetherianLevels Y)
  (hd : NoetherianLevels Z)

include hb hc in
/-- The noetherian source diagram contains each pulled-back noetherian stage. -/
theorem containsPullback (f : X ⟶ Y) (h : x ≫ f.app (op ⦋0⦌) = y) (V : PointedNHR y) :
    PointedHR.ContainsPullback (noetherianPointedHypercover x).ι f h
      ((noetherianPointedHypercover y).ι.obj V).as :=
  ⟨⟨(PointedHR.quotient x).obj (PointedHypercover.pullbackAlong f h V.obj.as),
    SimplicialHypercover.Noetherian.pullbackAlong hb hc f V.property⟩, rfl⟩

/-- The map on the pointed noetherian pro-homotopy type. -/
def proTypeMap (f : X ⟶ Y) (h : x ≫ f.app (op ⦋0⦌) = y) :
    proType hb x t ⟶ proType hc y t :=
  letI := isCofiltered hb x
  letI := isCofiltered hc y
  PointedHR.mapAlong t (containsPullback hb hc f h)

theorem proTypeMap_app (h : x ≫ f.app (op ⦋0⦌) = y) {U : PointedNHR x} {V : PointedNHR y}
    (p : PointedHypercover.MapOver f U.obj.as V.obj.as) :
    (proTypeMap t hb hc f h).app V =
      (proType hb x t).stage U (pointedHomotopyType.map (p.stage t)) := by
  have := isCofiltered hb x
  have := isCofiltered hc y
  exact PointedHR.mapAlong_app t (containsPullback hb hc f h) (i := U) (j := V) p

theorem proTypeMap_id (x : T ⟶ X _⦋0⦌) :
    proTypeMap t hb hb (𝟙 X) (x := x) (Category.comp_id _) = 𝟙 (proType hb x t) := by
  have := isCofiltered hb x
  exact PointedHR.mapAlong_id t (containsPullback hb hb (𝟙 X) (x := x) (Category.comp_id _))

theorem proTypeMap_comp (h : x ≫ f.app (op ⦋0⦌) = y) (k : y ≫ g.app (op ⦋0⦌) = z)
    (m : x ≫ (f ≫ g).app (op ⦋0⦌) = z) :
    proTypeMap t hb hc f h ≫ proTypeMap t hc hd g k = proTypeMap t hb hd (f ≫ g) m := by
  have := isCofiltered hb x
  have := isCofiltered hc y
  have := isCofiltered hd z
  exact PointedHR.mapAlong_comp t (containsPullback hb hc f h) (containsPullback hc hd g k)
    (containsPullback hb hd (f ≫ g) m)

/-- Naturality of the restriction from pointed hypercovers to noetherian ones. -/
@[reassoc]
theorem comparison_naturality (f : X ⟶ Y) (h : x ≫ f.app (op ⦋0⦌) = y) :
    comparison hb x t ≫ proTypeMap t hb hc f h =
      PointedHR.proTypeMap t f h ≫ comparison hc y t := by
  have := isCofiltered hb x
  have := isCofiltered hc y
  exact PointedHR.mapAlong_reindex t
    (noetherianPointedHypercover x).ι (noetherianPointedHypercover y).ι
    (PointedHR.containsPullback f h) (containsPullback hb hc f h)

end PointedNHR

end EtaleHomotopy
