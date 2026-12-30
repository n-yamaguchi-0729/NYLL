/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.ContinuousCorestriction
public import Nyll.GaloisCohomology.Topology.ContinuousH2FiniteIndexTrace
public import Nyll.GaloisCohomology.Topology.DiscreteOriginalH2Naturality

/-! # Restriction in degree two at an index coprime to the coefficient exponent -/

public section

namespace JannsenWingberg

open CategoryTheory ContinuousCohomology TopRep

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- On coefficients killed by `m`, restriction to an open subgroup of index coprime to
`m` detects degree-two classes. -/
theorem openRestriction_two_injective_of_coprime_exponent
    (X : TopRep.{u} ℤ G) (U : OpenSubgroup G) (m : ℕ)
    (hm : ∀ x : X, m • x = 0) (hIndex : m.Coprime U.toSubgroup.index) :
    Function.Injective (openRestriction X U 2) := by
  apply (injective_iff_map_eq_zero (openRestriction X U 2)).2
  intro x hx
  have hOrdinal : U.toSubgroup.index • x = 0 := by
    rw [← corestrict_openRestriction_two X U x, hx, map_zero]
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hIndex
    (addOrderOf_dvd_of_nsmul_eq_zero (nsmul_H2_eq_zero_of_coefficients X m hm x))
    (addOrderOf_dvd_of_nsmul_eq_zero hOrdinal))

omit [CompactSpace G] in
/-- An injective degree-two coefficient map after restriction is already injective when
restriction detects the degree-two classes of the original source coefficient. -/
theorem h2_map_injective_of_restriction {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {X Y : TopRep.{u} ℤ G} (r : H →ₜ* G) (f : X ⟶ Y)
    (hRes : Function.Injective (map r (𝟙 (res r.toMonoidHom X)) 2))
    (hLocal : Function.Injective
      (map (X := res r.toMonoidHom X) (Y := res r.toMonoidHom Y)
        (ContinuousMonoidHom.id H) ((resFunctor r.toMonoidHom).map f) 2)) :
    Function.Injective (map (ContinuousMonoidHom.id G) f 2) := by
  let fH : res r.toMonoidHom X ⟶ res r.toMonoidHom Y := (resFunctor r.toMonoidHom).map f
  let IG := ContinuousMonoidHom.id G
  let IH := ContinuousMonoidHom.id H
  have hMap (x : continuousCohomology 2 X) :
      map IH fH 2 (map r (𝟙 (res r.toMonoidHom X)) 2 x) =
        map r (𝟙 (res r.toMonoidHom Y)) 2 (map IG f 2 x) := by
    calc
      _ = map r fH 2 x :=
        map_comp_eq_apply r IH r (𝟙 _) fH fH (fun _ => rfl) (fun _ => rfl) 2 x
      _ = _ := (map_comp_eq_apply IG r r f (𝟙 _) fH (fun _ => rfl) (fun _ => rfl) 2 x).symm
  intro x y hxy
  apply hRes
  apply hLocal
  exact (hMap x).trans ((congrArg (map r (𝟙 (res r.toMonoidHom Y)) 2) hxy).trans (hMap y).symm)

end JannsenWingberg
