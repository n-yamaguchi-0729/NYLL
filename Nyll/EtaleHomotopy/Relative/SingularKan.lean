/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.HornGluing
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The singular simplicial set is a Kan complex

Compatible singular faces glue on the geometric horn. The explicit
retraction of the full simplex onto the horn supplies a filler, in
every dimension and for an arbitrary topological space.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.GeometricHorn

variable {n m : ℕ} {i : Fin (n + 2)} {X : SSet.{u}}
  {f : ∀ (j : Fin (n + 2)), j ≠ i → (Δ[n] ⟶ X)}

/-- Simplicial compatibility on arbitrary common ordered subsimplices. -/
theorem simplex_overlap (hf : SSet.horn.IsCompatible f) (j k : Face i)
    (a b : ⦋m⦌ ⟶ ⦋n⦌) (e : a ≫ SimplexCategory.δ j.val = b ≫ SimplexCategory.δ k.val) :
    X.map a.op (SSet.yonedaEquiv (f j.val j.property)) =
      X.map b.op (SSet.yonedaEquiv (f k.val k.property)) := by
  have h : SSet.stdSimplex.map a ≫ SSet.horn.ι.{u} i j.val j.property =
      SSet.stdSimplex.map b ≫ SSet.horn.ι i k.val k.property := by
    apply (cancel_mono (SSet.horn.{u} (n + 1) i).ι).mp
    rw [Category.assoc, Category.assoc, SSet.horn.ι_ι, SSet.horn.ι_ι]
    exact (SSet.stdSimplex.map_comp a (SimplexCategory.δ j.val)).symm.trans
      ((congrArg SSet.stdSimplex.map e).trans
        (SSet.stdSimplex.map_comp b (SimplexCategory.δ k.val)))
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality,
    ← hf.ι_desc j.val j.property, ← hf.ι_desc k.val k.property,
    ← Category.assoc, h, Category.assoc]

variable {Y : TopCat.{u}} {g : ∀ (j : Fin (n + 2)), j ≠ i → (Δ[n] ⟶ TopCat.toSSet.obj Y)}

/-- The continuous maps on the faces of a singular horn. -/
def singularFaces (g : ∀ (j : Fin (n + 2)), j ≠ i → (Δ[n] ⟶ TopCat.toSSet.obj Y))
    (j : Face i) : C(StdSimplex ℝ (Fin (n + 1)), Y) :=
  Y.toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv (g j.val j.property))

/-- Simplicial compatibility implies geometric compatibility. -/
theorem compatible_singularFaces (hg : SSet.horn.IsCompatible g) :
    Compatible (singularFaces g) := by
  intro j k m a b s he
  let α : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk a
  let β : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk b
  have h : α ≫ SimplexCategory.δ j.val = β ≫ SimplexCategory.δ k.val := by
    ext r
    exact congrArg Fin.val (DFunLike.congr_fun he r)
  exact congrArg (fun x => Y.toSSetObjEquiv (op ⦋m⦌) x s) (simplex_overlap hg j k α β h)

/-- Fill the singular horn by projecting the full simplex onto the horn. -/
def singularFiller (hg : SSet.horn.IsCompatible g) : Δ[n + 1] ⟶ TopCat.toSSet.obj Y :=
  SSet.yonedaEquiv.symm ((Y.toSSetObjEquiv (op ⦋n + 1⦌)).symm
    (compatible_singularFaces hg).extend)

/-- The prescribed faces are unchanged by the extension. -/
theorem singularFiller_face (hg : SSet.horn.IsCompatible g)
    (j : Fin (n + 2)) (hj : j ≠ i) :
    SSet.stdSimplex.δ j ≫ singularFiller hg = g j hj := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, singularFiller, Equiv.apply_symm_apply]
  apply (Y.toSSetObjEquiv (op ⦋n⦌)).injective
  exact ContinuousMap.ext ((compatible_singularFaces hg).extend_face ⟨j, hj⟩)

/-- The singular simplicial set of any topological space is fibrant. -/
instance singularKanComplex (Y : TopCat.{u}) : SSet.KanComplex (TopCat.toSSet.obj Y) :=
  SSet.KanComplex.iff.mpr (fun _ _ _ hg => ⟨singularFiller hg, singularFiller_face hg⟩)

end EtaleHomotopy.GeometricHorn
