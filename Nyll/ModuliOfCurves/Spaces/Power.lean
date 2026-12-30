/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Spaces.AffineBaseChangeLocal
public import StacksFrontier.AlgebraicGeometry.Spaces.FibreProduct
public import StacksFrontier.AlgebraicGeometry.Spaces.Presentation

/-!
# Finite relative powers of algebraic spaces

Keeping the common base point as part of a tuple handles the empty label set
and allows us to impose a specified structure map on sections later.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Spaces

open CategoryTheory AlgebraicGeometry

universe u

section Presheaf

variable {C : Type (u + 1)} [Category.{u} C] {F G : Cᵒᵖ ⥤ Type u} (p : F ⟶ G)

/-- A tuple of points over a single base point. -/
@[ext]
structure Tuple (ι : Type) (T : Cᵒᵖ) where
  /-- The common point of the base. -/
  base : G.obj T
  /-- One point of the total space per label. -/
  coord : ι → F.obj T
  /-- All points have the specified image in the base. -/
  over : ∀ i, p.app T (coord i) = base

/-- The presheaf of tuples, before removing the partial diagonals. -/
def power (ι : Type) : Cᵒᵖ ⥤ Type u where
  obj T := Tuple p ι T
  map g := ↾fun t => ⟨G.map g t.base, fun i => F.map g (t.coord i),
    fun i => (p.naturality_apply g (t.coord i)).trans (congrArg (G.map g) (t.over i))⟩
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro t
    exact Tuple.ext (ConcreteCategory.congr_hom (G.map_id T) t.base)
      (funext fun i => ConcreteCategory.congr_hom (F.map_id T) (t.coord i))
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro t
    exact Tuple.ext (ConcreteCategory.congr_hom (G.map_comp g h) t.base)
      (funext fun i => ConcreteCategory.congr_hom (F.map_comp g h) (t.coord i))

/-- The structure morphism of the relative power. -/
def proj (ι : Type) : power p ι ⟶ G where
  app _ := ↾Tuple.base
  naturality _ _ _ := rfl

/-- Evaluation at a label. -/
def eval {ι : Type} (i : ι) : power p ι ⟶ F where
  app _ := ↾fun t => t.coord i
  naturality _ _ _ := rfl

theorem eval_over {ι : Type} (i : ι) : eval p i ≫ p = proj p ι := by
  ext T t
  exact t.over i

/-- Retain or repeat the labels of a tuple. -/
def reindex {ι κ : Type} (e : κ → ι) : power p ι ⟶ power p κ where
  app _ := ↾fun t => ⟨t.base, t.coord ∘ e, fun i => t.over (e i)⟩
  naturality _ _ _ := rfl

/-- A bijection of label sets induces an isomorphism of relative powers. -/
def powerIso {ι κ : Type} (e : κ ≃ ι) : power p ι ≅ power p κ where
  hom := reindex p e
  inv := reindex p e.symm
  hom_inv_id := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro t
    exact Tuple.ext rfl (funext fun i => congrArg t.coord (e.apply_symm_apply i))
  inv_hom_id := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro t
    exact Tuple.ext rfl (funext fun i => congrArg t.coord (e.symm_apply_apply i))

/-- The empty relative power is the base. -/
def emptyPowerIso : power p PEmpty ≅ G where
  hom := proj p _
  inv :=
    { app := fun _ => ↾fun x => ⟨x, PEmpty.elim, fun i => i.elim⟩
      naturality := by
        intro T U g
        apply ConcreteCategory.hom_ext
        intro t
        exact Tuple.ext rfl (funext fun i => i.elim) }
  hom_inv_id := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro t
    exact Tuple.ext rfl (funext fun i => i.elim)
  inv_hom_id := rfl

/-- Adding one point is a fiber product over the base. -/
theorem power_isPullback (ι : Type) :
    IsPullback (reindex p (some : ι → Option ι)) (eval p none) (proj p ι) p := by
  refine isPullback_of_existsUnique_app (eval_over p none).symm ?_
  intro T t x hx
  let s : Tuple p (Option ι) T :=
    ⟨t.base, fun i => i.elim x t.coord, by
      intro i
      cases i with
      | none => exact hx.symm
      | some i => exact t.over i⟩
  refine ⟨s, ⟨rfl, rfl⟩, ?_⟩
  rintro a ⟨ha, hax⟩
  refine Tuple.ext (congrArg (fun b : Tuple p ι T => b.base) ha) ?_
  funext i
  cases i with
  | none => exact hax
  | some i => exact congrArg (fun b : Tuple p ι T => b.coord i) ha

end Presheaf

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The relative power of algebraic spaces is algebraic, including for zero labels. -/
theorem power_algebraic (p : F ⟶ G) (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (ι : Type) [Finite ι] :
    IsAlgebraicSpace B S hS (power p ι) := by
  refine Finite.induction_empty_option
    (P := fun α => IsAlgebraicSpace B S hS (power p α)) ?_ ?_ ?_ ι
  · intro α β e h
    exact AlgebraicGeometry.isAlgebraicSpace_of_iso B S hS (powerIso p e) h
  · exact AlgebraicGeometry.isAlgebraicSpace_of_iso B S hS (emptyPowerIso p) hG
  · intro α _ h
    exact isAlgebraicSpace_of_isPullback h hF hG.isSheaf hG.diagonal_representable
      (power_isPullback p α)

end Nyll.ModuliOfCurves.Spaces
