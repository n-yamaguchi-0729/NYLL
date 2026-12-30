/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.CohomologyVanishing
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeChange
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativePrimitivePull
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Homotopy
public import Nyll.EtaleHomotopy.Pro.Homotopy.Contraction

/-!
# Solving relative coboundary equations on refinements

The cylinder equation allows any local system on the cylinder. Contracting
onto the bottom face identifies it with the pullback of its restriction,
and the solution is obtained in the originally specified coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.Whitehead.Stage

open LocalSystem RelativeCylinder

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  (r : Stage f) (h : ProHoPointedSSet.CohomologicalEquivalence f) {n : ℕ}

include h

/-- A relative normalized cocycle has a relative primitive after strict refinement. -/
theorem exists_relative_primitive (L : LocalSystem r.B.right Ab.{u})
    (z : L.normalizedCocycles (n + 1))
    (hz : (L.restrictNormalized r.inc.right).f (n + 1) z.val = 0) :
    ∃ (s : Stage f) (d : Refinement s r)
      (v : (L.pullback d.tgt.right).normalizedCochains.X n),
      ((L.pullback d.tgt.right).restrictNormalized s.inc.right).f n v = 0 ∧
      (L.pullback d.tgt.right).normalizedCochains.d n (n + 1) v =
        (L.restrictNormalized d.tgt.right).f (n + 1) z.val := by
  have hv : (L.pullback r.inc.right).normalizedCochains.d n (n + 1) 0 =
      (L.restrictNormalized r.inc.right).f (n + 1) z.val := (map_zero _).trans hz.symm
  obtain ⟨s, d, hx⟩ := r.exists_relative_vanishing h L
    (L.relativePrimitiveObstruction r.inc.right z 0 hv)
  obtain ⟨v, hd, he⟩ := L.exists_restrictNormalized_primitive_of_pull_zero d.incSquare z 0 hv hx
  exact ⟨s, d, v, he.trans (map_zero _), hd⟩

variable (L : LocalSystem (r.B.right ⊗ Δ[1]) Ab.{u})

/-- Vanishing with the wall and both ends fixed, for arbitrary cylinder coefficients. -/
theorem exists_cylinder_vanishing_of_localSystem
    (x : L.relativeCohomology (side r.inc.right).ι (n + 2)) :
    ∃ (s : Stage f) (d : Refinement s r),
      L.relativeCohomologyPull (sideSquare d.incSquare) (n + 2) x = 0 := by
  let K := L.pullback SSet.ι₀
  let e : L ≅ K.pullback (fst r.B.right Δ[1]) :=
    (L.pullbackIsoOfHomotopy (cylinderContraction r.B.right)).symm
  obtain ⟨s, d, hx⟩ := r.exists_cylinder_vanishing h K
    (homologyMap (relativeChange (side r.inc.right).ι e.hom) (n + 2) x)
  exact ⟨s, d, relativeCohomologyPull_eq_zero_of_iso (sideSquare d.incSquare) e x hx⟩

/-- A cylinder cocycle vanishing on the two ends and the wall admits a primitive
with the same vanishing after strict refinement. -/
theorem exists_cylinder_primitive (z : L.normalizedCocycles (n + 2))
    (hz : (L.restrictNormalized (side r.inc.right).ι).f (n + 2) z.val = 0) :
    ∃ (s : Stage f) (d : Refinement s r)
      (v : (L.pullback (d.tgt.right ▷ Δ[1])).normalizedCochains.X (n + 1)),
      ((L.pullback (d.tgt.right ▷ Δ[1])).restrictNormalized (side s.inc.right).ι).f (n + 1) v =
        0 ∧
      (L.pullback (d.tgt.right ▷ Δ[1])).normalizedCochains.d (n + 1) (n + 2) v =
        (L.restrictNormalized (d.tgt.right ▷ Δ[1])).f (n + 2) z.val := by
  have hv : (L.pullback (side r.inc.right).ι).normalizedCochains.d (n + 1) (n + 2) 0 =
      (L.restrictNormalized (side r.inc.right).ι).f (n + 2) z.val := (map_zero _).trans hz.symm
  obtain ⟨s, d, hx⟩ := r.exists_cylinder_vanishing_of_localSystem h L
    (L.relativePrimitiveObstruction (side r.inc.right).ι z 0 hv)
  obtain ⟨v, hd, he⟩ := L.exists_restrictNormalized_primitive_of_pull_zero (sideSquare d.incSquare)
    z 0 hv hx
  exact ⟨s, d, v, he.trans (map_zero _), hd⟩

end EtaleHomotopy.Whitehead.Stage
