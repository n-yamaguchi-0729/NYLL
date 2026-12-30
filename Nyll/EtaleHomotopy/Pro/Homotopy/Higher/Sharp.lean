/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Stability

/-!
# A weak equivalence induces isomorphisms on all positive homotopy pro-groups

Friedlander, Theorem 6.2, implication (a) to (b) in every positive
degree. The groups are those of the actual geometric realizations.
The index shift comes from using the ordinary `(k + 1)`-coskeleton
at stage `k` of the derived tower.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy

variable (n : ℕ) [NeZero n]

/-- The ordinary coskeleton unit in dimension at least `n+1` induces
an isomorphism on the `n`th homotopy group of the realization. -/
theorem Coskeleton.isIso_pointedUnit_realizedπ (A : PointedSSet.{u}) (k : ℕ) (h : n ≤ k) :
    IsIso ((realizedπ n).map ((pointedUnit (k + 1)).app A)) :=
  Higher.isIso_of_low_degrees _ (fun _ hd ↦ unit_app A.right (hd.trans (Nat.succ_le_succ h)))

/-- Every weak equivalence of pointed pro-homotopy types induces isomorphisms
on the full family of positive homotopy pro-groups. -/
theorem isIso_π_of_weakEquivalence {X Y : Pro.{w, t} HoPointedSSet.{u}}
    (f : X ⟶ Y) (hf : proWeakEquivalences f) : IsIso ((homotopyProπ n).map f) :=
  Higher.isIso_of_stable_units n (Coskeleton.isIso_pointedUnit_realizedπ n) f hf

/-- Positive homotopy pro-groups on concrete pointed pro-simplicial sets. -/
def ProSSet.realizedπ : Pro.{w, t} PointedSSet.{u} ⥤ Pro.{w, t} GrpCat.{u} :=
  Pro.map (EtaleHomotopy.realizedπ n)

/-- The localized homotopy groups recover the actual realized homotopy groups
on a concrete pointed pro-simplicial set. -/
def homotopyProπIso :
    Pro.map.{w, t} pointedHomotopyType.{u} ⋙ homotopyProπ n ≅ ProSSet.realizedπ n :=
  eqToIso (Pro.map_comp pointedHomotopyType (homotopyπ n)).symm ≪≫
    Pro.mapNatIso (homotopyπIso n)

/-- The concrete version for pro-morphisms of pointed simplicial sets. -/
theorem ProSSet.isIso_realizedπ_of_weakEquivalence {X Y : Pro.{w, t} PointedSSet.{u}}
    (f : X ⟶ Y) (hf : proWeakEquivalences ((Pro.map pointedHomotopyType).map f)) :
    IsIso ((realizedπ n).map f) :=
  (NatIso.isIso_map_iff (homotopyProπIso n) f).mp (isIso_π_of_weakEquivalence n _ hf)

end EtaleHomotopy
