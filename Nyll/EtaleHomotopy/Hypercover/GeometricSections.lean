/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.SectionBoundary
public import Nyll.EtaleHomotopy.Hypercover.Relative
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Extension over monomorphisms at a geometric point

A hypercover evaluated at a geometric point fills every simplicial boundary.
The cell decomposition of monomorphisms of simplicial sets gives extension
along arbitrary monomorphisms. We will apply it to the boundary of a prism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Hypercover

variable {X : Scheme.{u}} (U : Hypercover X) {P : PointFamily.{u}} {i : P.ι}
  (p : P.spec i ⟶ X)

/-- Every map from a boundary to a geometric fiber extends across the simplex. -/
theorem extends_boundary {n : ℕ} (v : (∂Δ[n] : SSet) ⟶ U.sections p) :
    ∃ t : Δ[n] ⟶ U.sections p, (∂Δ[n]).ι ≫ t = v := by
  have := U.surjective n
  let b := EtaleDiagram.sectionBoundary v
  obtain ⟨z, hz⟩ := exists_geometric_lift (U.comparison n trivial) b.lift
  have hπ : z ≫ U.π n trivial = p := by
    rw [← U.comparison_π, ← Category.assoc, hz, EtaleDiagram.Boundary.lift_π]
  let x : U.sections p _⦋n⦌ := ⟨z, hπ⟩
  refine ⟨SSet.yonedaEquiv.symm x, boundary_hom_ext ?_⟩
  intro m a hm
  change (SSet.yonedaEquiv.symm x).app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm a) = _
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  apply Subtype.ext
  change z ≫ U.map a trivial trivial = b.app a hm
  have e := congrArg (· ≫ (U.prior n trivial).face a hm) hz
  rw [Category.assoc, EtaleDiagram.comparison_face, EtaleDiagram.Boundary.lift_face] at e
  exact e

/-- The geometric fiber has the right lifting property against every monomorphism. -/
theorem rlp_sections :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from (U.sections p)) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro v g sq
  obtain ⟨t, ht⟩ := U.extends_boundary p v
  exact ⟨⟨⟨t, ht, terminal.hom_ext _ _⟩⟩⟩

/-- A geometric fiber of a hypercover is injective with respect to all
monomorphisms of simplicial sets. -/
theorem extends_mono {K L : SSet.{u}} (j : K ⟶ L) [Mono j] (v : K ⟶ U.sections p) :
    ∃ t : L ⟶ U.sections p, j ≫ t = v := by
  have := U.rlp_sections p j (show Mono j from inferInstance)
  have sq : CommSq v j (terminal.from _) (terminal.from L) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

end Hypercover

end EtaleHomotopy
