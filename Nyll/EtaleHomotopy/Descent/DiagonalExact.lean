/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.DiagonalHomotopy
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Acyclicity of the diagonal from acyclicity of the rows

The outer décalage maps onto the given bisimplicial object. Its diagonal
retracts up to homotopy onto the zeroth row. The kernel again has acyclic
rows, so the long exact homology sequence gives the result by induction
on the degree, without a boundedness hypothesis on the rows.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

universe v u

namespace EtaleHomotopy.Bisimplicial

open SimplicialObject

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The alternating face complex carries short exact sequences to short exact sequences. -/
theorem exact_chains {S : ShortComplex (SimplicialObject C)} (h : S.ShortExact) :
    (S.map (alternatingFaceMapComplex C)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  exact h.map_of_exact ((evaluation _ C).obj (op ⦋n⦌))

/-- The diagonal chain complex is exact as a functor of the two-variable diagram. -/
theorem exact_diagChains {S : ShortComplex (SimplicialObject (SimplicialObject C))}
    (h : S.ShortExact) :
    ((S.map (diag C)).map (alternatingFaceMapComplex C)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  exact (h.map_of_exact ((evaluation _ (SimplicialObject C)).obj (op ⦋n⦌))).map_of_exact
    ((evaluation _ C).obj (op ⦋n⦌))

variable (X : SimplicialObject (SimplicialObject C))

/-- Every row has acyclic alternating chains. -/
def RowsAcyclic : Prop :=
  ∀ s, ((alternatingFaceMapComplex C).obj (X.obj s)).Acyclic

/-- Kernel sequence of the zeroth face from the outer décalage. -/
abbrev decSequence : ShortComplex (SimplicialObject (SimplicialObject C)) :=
  ShortComplex.mk (kernel.ι (decδ₀ X)) (decδ₀ X) (kernel.condition _)

theorem decSequence_shortExact : (decSequence X).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((decSequence X).exact_of_f_is_kernel
    (kernelIsKernel (decδ₀ X))) (inferInstanceAs (Mono (kernel.ι (decδ₀ X)))) ?_
  rw [NatTrans.epi_iff_epi_app]
  intro s
  exact epi_of_epi_fac (X.δ_comp_σ_self' (n := s.unop.len) (i := 0) (j := 0) rfl)

theorem decKernel_acyclic (h : RowsAcyclic X) : RowsAcyclic (kernel (decδ₀ X)) := by
  intro s i
  have e := exact_chains ((decSequence_shortExact X).map_of_exact
    ((evaluation _ (SimplicialObject C)).obj s))
  refine e.exactAt_X₁ i ?_ ?_
  · exact ((HomologicalComplex.exactAt_iff_isZero_homology _ i).mp
      (h (SimplexCategory.shift.op.obj s) i)).mono _
  · intro j _
    exact ((HomologicalComplex.exactAt_iff_isZero_homology _ j).mp (h s j)).epi _

/-- The diagonal of a bisimplicial object with acyclic rows is acyclic. -/
theorem diag_acyclic (h : RowsAcyclic X) :
    ((alternatingFaceMapComplex C).obj ((diag C).obj X)).Acyclic := by
  intro n
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    have e := exact_diagChains (decSequence_shortExact X)
    have hd := (quasiIsoAt_iff_exactAt' (decEquiv X).hom n
      (h (op ⦋0⦌) n)).mp inferInstance
    refine e.exactAt_X₃ n ((HomologicalComplex.exactAt_iff_isZero_homology _ n).mp hd |>.epi _) ?_
    intro j hj
    have hj' : j < n := by
      change j + 1 = n at hj
      exact Nat.lt_of_succ_le hj.le
    exact ((HomologicalComplex.exactAt_iff_isZero_homology _ j).mp
      (ih j hj' _ (decKernel_acyclic X h))).mono _

/-- An acyclic kernel of a degreewise epimorphism suffices to compute homology. -/
theorem quasiIso_of_acyclic_kernel {S : ShortComplex (ChainComplex C ℕ)} (h : S.ShortExact)
    (ha : S.X₁.Acyclic) : QuasiIso S.g := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have z (i : ℕ) := (S.X₁.exactAt_iff_isZero_homology i).mp (ha i)
  have : Mono (HomologicalComplex.homologyMap S.g n) :=
    (h.homology_exact₂ n).mono_g ((z n).eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap S.g n) := by
    cases n with
    | zero =>
      have := h.epi_g
      exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0
        (fun j h ↦ Nat.succ_ne_zero j h)
    | succ n =>
      exact (h.homology_exact₃ (n + 1) n rfl).epi_f ((z n).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable {X} {Y : SimplicialObject (SimplicialObject C)}

/-- An epimorphism inducing quasi-isomorphisms of rows induces one on
diagonal chains. In particular this applies to augmented resolutions
viewed as maps to diagrams constant in the resolution direction. -/
theorem quasiIso_diag_of_epi (f : X ⟶ Y) [Epi f]
    (hf : ∀ s, QuasiIso ((alternatingFaceMapComplex C).map (f.app s))) :
    QuasiIso ((alternatingFaceMapComplex C).map ((diag C).map f)) := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have h : S.ShortExact := ShortComplex.ShortExact.mk'
    (S.exact_of_f_is_kernel (kernelIsKernel f)) (inferInstanceAs (Mono (kernel.ι f)))
    (inferInstanceAs (Epi f))
  apply quasiIso_of_acyclic_kernel (exact_diagChains h)
  apply diag_acyclic
  intro s
  exact (exact_chains (h.map_of_exact
    ((evaluation _ (SimplicialObject C)).obj s))).acyclic_X₁ (hf s)

end EtaleHomotopy.Bisimplicial
