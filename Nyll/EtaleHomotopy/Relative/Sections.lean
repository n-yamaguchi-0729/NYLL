/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Prism

/-!
# Relative lifting on geometric sections

At a geometric point a special morphism lifts against all monomorphisms.
Applying this to the boundary of a prism gives extensions of paths with
both endpoints and the entire image path prescribed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram.Hom.IsSpecial

open MonoidalCategory Prism

variable {X Y : Scheme.{u}} {U : EtaleDiagram X allDegrees} {V : EtaleDiagram Y allDegrees}
  {f : X ⟶ Y} {φ : U.Hom V f} (hφ : φ.IsSpecial)
  {P : PointFamily.{u}} {i : P.ι} (p : P.spec i ⟶ X)

include hφ

/-- Geometric sections of a special map have the right lifting property
against all monomorphisms of simplicial sets. -/
theorem rlp_postcomp :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (φ.postcomp p) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro v g sq
  obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  let b := sectionBoundary v
  have hb : b.lift ≫ (φ.prior n trivial).matchingMap = y.val ≫ V.comparison n trivial := by
    apply matching_ext
    · rw [Category.assoc, matchingMap_π, Boundary.lift_π_assoc, Category.assoc,
        comparison_π, y.property]
    · intro m a hm
      rw [Category.assoc, matchingMap_face, Boundary.lift_face_assoc, Category.assoc,
        comparison_face]
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋m⦌))
        (boundarySimplex a hm)
      change (φ.postcomp p).app _ (v.app _ (boundarySimplex a hm)) =
        (SSet.yonedaEquiv.symm y).app _ (SSet.stdSimplex.objEquiv.symm a) at e
      rw [SSet.yonedaEquiv_symm_app_objEquiv_symm] at e
      exact congrArg (fun z : V.sections (p ≫ f) _⦋m⦌ => z.val) e
  obtain ⟨z, hz, he⟩ := hφ.exists_lift b.lift y.val hb
  let x : U.sections p _⦋n⦌ := ⟨z, by
    rw [← U.comparison_π, ← Category.assoc, hz, Boundary.lift_π]⟩
  refine ⟨⟨⟨SSet.yonedaEquiv.symm x, boundary_hom_ext ?_, ?_⟩⟩⟩
  · intro m a hm
    change (SSet.yonedaEquiv.symm x).app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm a) = _
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    apply Subtype.ext
    have e := congrArg (· ≫ (U.prior n trivial).face a hm) hz
    rw [Category.assoc, comparison_face, Boundary.lift_face] at e
    exact e
  · rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm (Subtype.ext he)

/-- A lift over a prescribed prism, relative to the side and both ends. -/
theorem extends_prism {K : SSet.{u}} (A : K.Subcomplex)
    (z : Fin 2 → (K ⟶ U.sections p)) (g : (A : SSet) ⊗ Δ[1] ⟶ U.sections p)
    (d : K ⊗ Δ[1] ⟶ V.sections (p ≫ f))
    (h : ∀ e, endMap _ e ≫ g = A.ι ≫ z e)
    (hg : g ≫ φ.postcomp p = A.ι ▷ Δ[1] ≫ d)
    (hz : ∀ e, z e ≫ φ.postcomp p = endMap K e ≫ d) :
    ∃ t : K ⊗ Δ[1] ⟶ U.sections p, A.ι ▷ Δ[1] ≫ t = g ∧
      (∀ e, endMap K e ≫ t = z e) ∧ t ≫ φ.postcomp p = d := by
  have sq := SSet.Subcomplex.unionProd.isPushout A (∂Δ[1])
  let w := sq.desc (ends z) g (ends_compatibility A.ι z g h)
  have comm : CommSq w (A.unionProd (∂Δ[1])).ι (φ.postcomp p) d := by
    constructor
    apply sq.hom_ext
    · rw [← Category.assoc, IsPushout.inl_desc, ← Category.assoc,
        SSet.Subcomplex.unionProd.ι₁_ι]
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨x, j⟩
      obtain ⟨e, rfl⟩ : ∃ e, boundaryPoint m e = j := ⟨_, boundaryPoint_label j⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hz e) m) x
    · rw [← Category.assoc, IsPushout.inr_desc, ← Category.assoc,
        SSet.Subcomplex.unionProd.ι₂_ι, hg]
  have := hφ.rlp_postcomp p (A.unionProd (∂Δ[1])).ι (show Mono _ from inferInstance)
  refine ⟨comm.lift, ?_, endMap_eq_of_ends comm.lift z ?_, comm.fac_right⟩
  · rw [← SSet.Subcomplex.unionProd.ι₂_ι_assoc, comm.fac_left]
    exact sq.inr_desc _ _ _
  · rw [← SSet.Subcomplex.unionProd.ι₁_ι_assoc, comm.fac_left]
    exact sq.inl_desc _ _ _

end EtaleHomotopy.EtaleDiagram.Hom.IsSpecial
