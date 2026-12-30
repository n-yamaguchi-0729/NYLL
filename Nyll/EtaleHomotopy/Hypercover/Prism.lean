/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.GeometricSections
public import Nyll.EtaleHomotopy.Hypercover.Path

/-!
# Extending over the boundary of a prism

The boundary is the union of the two ends and the product of the side
boundary with the whole interval. A geometric fiber of a hypercover
extends every compatible choice of maps on these two subcomplexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open MonoidalCategory

namespace Prism

variable {K L M : SSet.{u}}

/-- The simplex constant at an endpoint of the interval. -/
def vertex (m : SimplexCategoryᵒᵖ) (i : Fin 2) : (Δ[1] : SSet.{u}).obj m :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋1⦌ i)

theorem vertex_map {m n : SimplexCategoryᵒᵖ} (a : n ⟶ m) (i : Fin 2) :
    (Δ[1] : SSet.{u}).map a (vertex n i) = vertex m i := rfl

/-- The inclusion at an endpoint into the simplicial cylinder. -/
def endMap (K : SSet.{u}) (i : Fin 2) : K ⟶ K ⊗ Δ[1] where
  app m := TypeCat.ofHom fun x => (x, vertex m i)
  naturality _ _ _ := rfl

/-- Each endpoint belongs to the boundary of the interval. -/
def boundaryPoint (m : SimplexCategoryᵒᵖ) (i : Fin 2) : (∂Δ[1] : SSet.{u}).obj m :=
  ⟨vertex m i, by
    apply (SSet.mem_boundary_iff_notMem_range (d := m.unop.len) _).mpr
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, fun ⟨_, he⟩ => hj he.symm⟩⟩

/-- Read the endpoint of a simplex on the boundary of the interval. -/
def label {m : SimplexCategoryᵒᵖ} (x : (∂Δ[1] : SSet.{u}).obj m) : Fin 2 :=
  SSet.stdSimplex.asOrderHom x.val 0

theorem boundaryPoint_label {m : SimplexCategoryᵒᵖ} (x : (∂Δ[1] : SSet.{u}).obj m) :
    boundaryPoint m (label x) = x := by
  obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range (d := m.unop.len) x.val).mp x.property
  apply Subtype.ext
  apply SSet.stdSimplex.ext (d := m.unop.len)
  intro j
  change SSet.stdSimplex.asOrderHom x.val 0 = SSet.stdSimplex.asOrderHom x.val j
  have h₀ : SSet.stdSimplex.asOrderHom x.val 0 ≠ k := fun e => hk ⟨0, e⟩
  have h₁ : SSet.stdSimplex.asOrderHom x.val j ≠ k := fun e => hk ⟨j, e⟩
  omega

/-- The map on the two ends of a cylinder prescribed by a pair of maps. -/
def ends (f : Fin 2 → (K ⟶ M)) : K ⊗ (∂Δ[1] : SSet) ⟶ M where
  app m := TypeCat.ofHom fun x => (f (label x.2)).app m x.1
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, i⟩
    obtain ⟨e, rfl⟩ : ∃ e, boundaryPoint n e = i := ⟨_, boundaryPoint_label i⟩
    exact ConcreteCategory.congr_hom ((f e).naturality a) x

/-- Compatibility on the common boundary of the ends and the sides. -/
theorem ends_compatibility (i : L ⟶ K) (f : Fin 2 → (K ⟶ M)) (g : L ⊗ Δ[1] ⟶ M)
    (h : ∀ e, endMap L e ≫ g = i ≫ f e) :
    i ▷ (∂Δ[1] : SSet) ≫ ends f = L ◁ (∂Δ[1]).ι ≫ g := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ ?_
  rintro ⟨x, j⟩
  obtain ⟨e, rfl⟩ : ∃ e, boundaryPoint m e = j := ⟨_, boundaryPoint_label j⟩
  have eq := NatTrans.congr_app (h e).symm m
  exact ConcreteCategory.congr_hom eq x

theorem endMap_eq_of_ends (t : K ⊗ Δ[1] ⟶ M) (f : Fin 2 → (K ⟶ M))
    (h : K ◁ (∂Δ[1]).ι ≫ t = ends f) (i : Fin 2) : endMap K i ≫ t = f i := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  have eq := NatTrans.congr_app h m
  let y : (K ⊗ (∂Δ[1] : SSet)).obj m := (x, boundaryPoint m i)
  exact ConcreteCategory.congr_hom eq y

end Prism

open Prism

/-- A geometric fiber admits a path with prescribed endpoints and prescribed
restriction to a subcomplex, provided these data agree on the overlap. -/
theorem Hypercover.extends_prism {X : Scheme.{u}} (U : Hypercover X)
    {P : PointFamily.{u}} {i : P.ι} (p : P.spec i ⟶ X)
    {K : SSet.{u}} (A : K.Subcomplex) (f : Fin 2 → (K ⟶ U.sections p))
    (g : (A : SSet) ⊗ Δ[1] ⟶ U.sections p)
    (h : ∀ e, endMap _ e ≫ g = A.ι ≫ f e) :
    ∃ t : K ⊗ Δ[1] ⟶ U.sections p, A.ι ▷ Δ[1] ≫ t = g ∧ ∀ e, endMap K e ≫ t = f e := by
  have sq := SSet.Subcomplex.unionProd.isPushout A (∂Δ[1])
  let d := sq.desc (ends f) g (ends_compatibility A.ι f g h)
  obtain ⟨t, ht⟩ := U.extends_mono p (A.unionProd (∂Δ[1])).ι d
  refine ⟨t, ?_, endMap_eq_of_ends t f ?_⟩
  · rw [← SSet.Subcomplex.unionProd.ι₂_ι_assoc, ht]
    exact sq.inr_desc _ _ _
  · rw [← SSet.Subcomplex.unionProd.ι₁_ι_assoc, ht]
    exact sq.inl_desc _ _ _

end EtaleHomotopy
