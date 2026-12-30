/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.ParallelGraph
public import Nyll.ModuliOfCurves.Comparison.ChartFaithful

/-!
# Full faithfulness of complex realization
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Point

variable {X : Scheme.{0}} [IsAffine X] [LocallyConnectedSpace X]
    {r : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType r] {A B : FiniteEtale X}

/-- A map of local systems on the complex points of an affine scheme
of finite type comes from a map of finite étale covers. -/
theorem algebraize_fiber_map
    (φ : ∀ x : Point r, (FiniteEtale.fiber x.val).obj A ⟶ (FiniteEtale.fiber x.val).obj B)
    (h : ∀ {x y : Point r} (γ : Path.Homotopic.Quotient x y),
      (move A γ).hom ≫ φ y = φ x ≫ (move B γ).hom) :
    ∃ a : A ⟶ B, ∀ x : Point r, (FiniteEtale.fiber x.val).map a = φ x := by
  let α (x : Point r) (u : Above A x) : Above B x :=
    (geometricFiber B x).symm (φ x (geometricFiber A x u))
  have ha (x : Point r) (u : Above A x) :
      geometricFiber B x (α x u) = φ x (geometricFiber A x u) :=
    (geometricFiber B x).apply_symm_apply _
  have hp {x y : Point r} (γ : Path.Homotopic.Quotient x y) (u : Above A x) :
      α y ((covering r A).monodromy γ u) = (covering r B).monodromy γ (α x u) := by
    apply (geometricFiber B y).injective
    erw [ha y _, ← move_apply A γ u, ← move_apply B γ (α x u), ha x u]
    exact ConcreteCategory.congr_hom (h γ) _
  obtain ⟨a, ha'⟩ := algebraize_parallel α hp
  refine ⟨a, fun x => ?_⟩
  apply FintypeCat.hom_ext
  intro z
  obtain ⟨u, rfl⟩ := (geometricFiber A x).surjective z
  have hl : u.val.val ≫ a.left = (α x u).val.val :=
    (ha' u.val).trans (congrArg Point.val (onTotal_apply α x u))
  erw [send_map a (respects_map a x.val),
    geometricFiber_natural (A := A) (B := B) u (α x u) hl (respects_map a x.val), ha]

end Point

namespace FiniteTypeTests

universe v w

variable {D : Type w} [Category.{v} D] (q : D ⥤ Over (Spec (.of ℂ)))

/-- Fullness on all affine finite type tests over the complex numbers. -/
instance betti_full (d : Tests q) : ((betti q).realize d).Full where
  map_surjective {A B} φ := by
    let r := ((scheme q).obj d).hom
    have : LocallyOfFiniteType r := d.property.2
    let α (x : Point r) : (FiniteEtale.fiber x.val).obj A ⟶ (FiniteEtale.fiber x.val).obj B :=
      φ.app (FundamentalGroupoid.mk x)
    have h {x y : Point r} (γ : Path.Homotopic.Quotient x y) :
        (Point.move (r := r) A γ).hom ≫ α y = α x ≫ (Point.move (r := r) B γ).hom :=
      φ.naturality (show FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y from γ)
    obtain ⟨a, ha⟩ := Point.algebraize_fiber_map (r := r) (A := A) (B := B) α h
    refine ⟨a, ?_⟩
    apply NatTrans.ext
    funext x
    exact ha (chartPoint (scheme q) d x)

end FiniteTypeTests

end Nyll.ModuliOfCurves.Comparison
