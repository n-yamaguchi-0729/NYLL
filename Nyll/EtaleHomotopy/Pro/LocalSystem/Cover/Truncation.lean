/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.Cochains
public import Nyll.EtaleHomotopy.Pro.Completion.Coskeleton

/-!
# Local coefficients in the stable range of a coskeleton

The fibers over simplices of the domain are those over their images.
In degrees where the map of simplices is bijective, pullback of cochains
is precisely reindexing a product along an equivalence.
-/

@[expose] public section

open CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial

universe u s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{u} A] [HasProducts.{u} A]
  (L : LocalSystem X A)

/-- A bijection on simplices of a fixed dimension suffices for sections there. -/
theorem isIso_pullSections (f : Y ⟶ X) (n : SimplexCategory) [IsIso (f.app (op n))] :
    IsIso (L.pullSections f n) := by
  let e := Equiv.ofBijective _ ((CategoryTheory.isIso_iff_bijective (f.app (op n))).mp
    inferInstance)
  let i := Pi.reindex e (fun x : X.obj (op n) ↦ L.fiber x)
  have h : L.pullSections f n = i.inv := by
    refine (L.pullback f).sections_ext fun x ↦ ?_
    exact (L.pullSections_eval f x).trans (Pi.reindex_inv_π e _ x).symm
  rw [h]
  exact i.isIso_inv

variable [Preadditive A] [CategoryWithHomology A]

/-- Pullback on local cohomology in degree `q` only uses simplices through degree `q + 1`. -/
theorem isIso_pullCochains_of_truncation (f : Y ⟶ X) (q : ℕ)
    (h : ∀ m ≤ q + 1, IsIso (f.app (op ⦋m⦌))) :
    IsIso (homologyMap (L.pullCochains f) q) := by
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mp
  rw [quasiIsoAt_iff]
  have step (m : ℕ) (hm : m ≤ q + 1) : IsIso ((L.pullCochains f).f m) := by
    have := h m hm
    exact L.isIso_pullSections f ⦋m⦌
  have hp : (ComplexShape.up ℕ).prev q ≤ q + 1 := by
    cases q with
    | zero => rw [CochainComplex.prev_nat_zero]; decide
    | succ i => rw [CochainComplex.prev_nat_succ]; omega
  have : IsIso ((shortComplexFunctor _ _ q).map (L.pullCochains f)) :=
    @ShortComplex.isIso_of_isIso _ _ _ _ _ _ (step _ hp)
      (step _ (Nat.le_succ q)) (step _ (CochainComplex.next ℕ q).le)
  infer_instance

/-- The coskeleton unit induces an isomorphism with local coefficients in lower degrees. -/
theorem isIso_pullCochains_unit (X : SSet.{u}) {q n : ℕ} (h : q < n)
    (L : LocalSystem ((SSet.cosk n).obj X) A) :
    IsIso (homologyMap (L.pullCochains ((Coskeleton.unit n).app X)) q) :=
  L.isIso_pullCochains_of_truncation _ q fun _ hm ↦ Coskeleton.unit_app X (hm.trans h)

end EtaleHomotopy.LocalSystem
