/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.MappingClass.Marked

/-!
# Selecting labels on a pure mapping class

A path through maps fixing all the labels still fixes any subfamily.
The resulting homomorphisms compose in the order of the label embeddings.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.MappingClass

universe u v w w'

variable {X : Type u} [TopologicalSpace X] {ι : Type v} {κ : Type w} {τ : Type w'}
  (m : ι ↪ X) (p : κ ↪ ι)

/-- Restriction on the groups of homeomorphisms. -/
def selectHomeomorphism : marked m →* marked (p.trans m) :=
  Subgroup.inclusion (fun _ h => ⟨h.1, fun i => h.2 (p i)⟩)

/-- Forgetting labels keeps the same isotopy on the underlying surface. -/
def selectIsotopy {a b : marked m} (P : Isotopy m a b) :
    Isotopy (p.trans m) (selectHomeomorphism m p a) (selectHomeomorphism m p b) where
  slice t := selectHomeomorphism m p (P.slice t)
  source := by rw [P.source]
  target := by rw [P.target]
  continuous := P.continuous
  continuous_inv := P.continuous_inv

/-- Homomorphism of pure mapping class groups induced by a selection of labels. -/
def select : Pure m →* Pure (p.trans m) :=
  QuotientGroup.map (trivial m) (trivial (p.trans m)) (selectHomeomorphism m p) (by
    rintro a ⟨P⟩
    have Q := selectIsotopy m p P
    rw [map_one] at Q
    exact ⟨Q⟩)

@[simp]
theorem select_apply (a : marked m) :
    select m p (toPure m a) = toPure (p.trans m) (selectHomeomorphism m p a) := rfl

@[simp]
theorem select_refl (a : Pure m) : select m (Function.Embedding.refl ι) a = a := by
  obtain ⟨a, rfl⟩ := toPure_surjective m a
  rfl

theorem select_trans (r : τ ↪ κ) (a : Pure m) :
    select (p.trans m) r (select m p a) = select m (r.trans p) a := by
  obtain ⟨a, rfl⟩ := toPure_surjective m a
  rfl

end Nyll.ModuliOfCurves.MappingClass
