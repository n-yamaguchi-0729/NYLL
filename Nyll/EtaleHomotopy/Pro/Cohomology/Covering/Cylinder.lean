/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Transport
public import Nyll.EtaleHomotopy.Pro.Completion.Interval

/-!
# Lifting a simplicial homotopy

Truncating time at a second interval parameter deforms the cylinder
onto its initial end. Transporting an initial lift along this deformation
therefore lifts the whole homotopy. This construction does not assume
that the base or the covering simplicial set is Kan.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.CartesianCover

variable {A B C D : SSet.{u}} {p : A ⟶ B} {f g : C ⟶ B}

/-- A cylinder map, with its two restrictions as endpoints. -/
def homotopy (k : C ⊗ Δ[1] ⟶ B) : SSet.Homotopy (SSet.ι₀ ≫ k) (SSet.ι₁ ≫ k) where
  h := k
  h₀ := rfl
  h₁ := rfl
  rel := by
    refine SSet.hom_ext fun i ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact False.elim z.1.property

/-- A lifted homotopy induces the expected edge transport on vertices. -/
theorem along_of_lift (H : SSet.Homotopy f g) (L : C ⊗ Δ[1] ⟶ A) (e : L ≫ p = H.h) :
    Along p H.toSimplicialObjectHomotopy (SSet.ι₀ ≫ L) (SSet.ι₁ ≫ L) := by
  intro x
  let h := SSet.Edge.ofSimplicialObjectHomotopy (homotopy L).toSimplicialObjectHomotopy x
  refine ⟨h.edge, ?_, h.src_eq, h.tgt_eq⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌))
    ((SSet.yonedaEquiv.symm x ▷ Δ[1]).app _ (SSet.prodStdSimplex₁.nonDegenerateEquiv 0).val)

/-- Transport above a stationary vertex follows a degenerate edge. -/
theorem stationary (H : SSet.Homotopy f g) (u : D ⟶ C) (q : D ⟶ B)
    (w : u ▷ Δ[1] ≫ H.h = fst D Δ[1] ≫ q) (x : D _⦋0⦌) :
    H.toSimplicialObjectHomotopy.h 0 (u.app _ x) = B.σ 0 (q.app _ x) := by
  let z := (SSet.prodStdSimplex₁.nonDegenerateEquiv (p := 0) 0).val
  have e : SSet.yonedaEquiv.symm (u.app _ x) = SSet.yonedaEquiv.symm x ≫ u := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (SSet.yonedaEquiv.symm (u.app _ x) ▷ Δ[1] ≫ H.h).app _ z = _
  rw [e, comp_whiskerRight, Category.assoc, w, ← SSet.σ_naturality_apply]
  rfl

/-- Truncation provides a homotopy from the initial restriction to the cylinder map. -/
def sweep (H : SSet.Homotopy f g) : SSet.Homotopy (fst C Δ[1] ≫ f) H.h where
  h := SimplicialPath.truncate C ≫ H.h
  h₀ := by
    have e : SSet.ι₀ ≫ SimplicialPath.truncate C = fst C Δ[1] ≫ SSet.ι₀ := by
      refine SSet.hom_ext fun i ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      refine Prod.ext rfl (SSet.stdSimplex.ext (d := i.unop.len) _ _ fun j ↦ ?_)
      exact min_eq_right (Fin.zero_le _)
    change SSet.ι₀ ≫ SimplicialPath.truncate C ≫ H.h = fst C Δ[1] ≫ f
    rw [← Category.assoc, e, Category.assoc, H.h₀]
  h₁ := by
    have e : SSet.ι₁ ≫ SimplicialPath.truncate C = 𝟙 _ := by
      refine SSet.hom_ext fun i ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      refine Prod.ext rfl (SSet.stdSimplex.ext (d := i.unop.len) _ _ fun j ↦ ?_)
      exact min_eq_left (Fin.le_last _)
    change SSet.ι₁ ≫ SimplicialPath.truncate C ≫ H.h = H.h
    rw [← Category.assoc, e, Category.id_comp]
  rel := by
    refine SSet.hom_ext fun i ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact False.elim z.1.property

variable (hp : CartesianCover p)

include hp

/-- Lift a homotopy with prescribed initial lift. -/
theorem lift_homotopy (H : SSet.Homotopy f g) {u : C ⟶ A} (hu : u ≫ p = f) :
    ∃ L : C ⊗ Δ[1] ⟶ A, L ≫ p = H.h ∧ SSet.ι₀ ≫ L = u := by
  obtain ⟨L, hL, h⟩ := hp.transport (sweep H).toSimplicialObjectHomotopy
    (u := fst C Δ[1] ≫ u) (by rw [Category.assoc, hu])
  refine ⟨L, hL, hp.map_ext (by rw [Category.assoc, hL, H.h₀, hu]) ?_⟩
  intro x
  have w : (SSet.ι₀ (X := C) ▷ Δ[1]) ≫ (sweep H).h = fst C Δ[1] ≫ f := by
    change _ ≫ SimplicialPath.truncate C ≫ H.h = _
    rw [← Category.assoc, SimplicialPath.truncate_zero, Category.assoc, H.h₀]
  have e := h (SSet.ι₀.app _ x)
  rw [stationary _ _ _ w x, ← hu] at e
  exact hp.unique_tgt e (tracks_degenerate p (u.app _ x))

end EtaleHomotopy.CartesianCover
