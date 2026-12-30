/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Configuration.Forget
public import Nyll.ModuliOfCurves.Configuration.Small
public import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import Mathlib.Data.Fintype.Option

/-!
# Size of configuration schemes

Induct on the labels via the open immersion obtained by separating the
last label. This keeps the configuration in the same size cutoff as the
original schemes, without any finite type assumption on the family.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Configuration

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {S : Scheme.{u}} (X : Over S) [IsSeparated X.hom]

/-- A bijection of labels induces an isomorphism of relative configuration schemes. -/
def relabelIso {ι : Type v} {τ : Type w} [Finite ι] [Finite τ] (e : ι ≃ τ) :
    space X ι ≅ space X τ where
  hom := restrict X e.symm.toEmbedding
  inv := restrict X e.toEmbedding
  hom_inv_id := by
    apply hom_ext
    intro i
    rw [Category.assoc, restrict_eval, restrict_eval, Category.id_comp]
    exact congrArg (eval X ι) (e.symm_apply_apply i)
  inv_hom_id := by
    apply hom_ext
    intro i
    rw [Category.assoc, restrict_eval, restrict_eval, Category.id_comp]
    exact congrArg (eval X τ) (e.apply_symm_apply i)

variable {κ : Cardinal.{u}}

private theorem size_lt_iso {A B : Over S} (e : A ≅ B) (h : B.left.size < κ) :
    A.left.size < κ :=
  Scheme.size_lt_of_isOpenImmersion ((Over.forget S).map e.hom) h

/-- The site containing the base and the total space also contains every
finite ordered configuration of the family. -/
theorem size_lt (hS : S.size < κ) (hX : X.left.size < κ) (ι : Type v) [Finite ι] :
    (space X ι).left.size < κ := by
  let := Fintype.ofFinite ι
  refine Fintype.induction_empty_option
    (P := fun τ _ => (space X τ).left.size < κ) ?_ ?_ ?_ ι
  · intro α β hβ e h
    let := Fintype.ofEquiv β e.symm
    exact size_lt_iso (relabelIso X e.symm) h
  · exact size_lt_iso (emptyIso X _) hS
  · intro α hα h
    apply Scheme.size_lt_of_isOpenImmersion (forgetPair X α).left
    apply Scheme.size_lt_of_isOpenImmersion (Over.prodLeftIsoPullback (space X α) X).hom
    exact Scheme.size_pullback_lt (space X α).hom X.hom h hX

end Nyll.ModuliOfCurves.Configuration
