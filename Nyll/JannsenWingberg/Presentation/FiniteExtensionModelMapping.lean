/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModel

/-!
# The mapping property of the full finite-extension presentation

A continuous map out of the model is specified by its marked generators, the
two displayed relations, and the pro-`p` condition on the wild normal closure.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.Presentations ProCGroups.Generation

variable (p : ℕ) [Fact p.Prime] (f n s : ℕ) (g : ℤ_[p]ˣ)
  (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Every tuple satisfying the relative presentation gives a continuous map from the model. -/
def lift (v : Generator n → G)
    (ht : TamePresentation.relator (p ^ f) (v (Sum.inl .frobenius))
      (v (Sum.inl .inertia)) = 1)
    (hr : wildRelator p f n s g β a b (v (Sum.inl .frobenius))
      (v (Sum.inl .inertia)) (wildSequence n v) = 1)
    (hw : ProC.HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (Set.range (fun i : Fin (n + 1) => v (Sum.inr i))))) :
    Carrier p f n s g β a b →ₜ* G := by
  let ψ := FreeProfinite.lift v
  have hv : (fun j : Generator n => ψ (FreeProfinite.of j)) = v := by
    funext j
    exact FreeProfinite.lift_of v j
  have hseq : (fun i => ψ (wildSequence n FreeProfinite.of i)) = wildSequence n v := by
    funext i
    exact (map_wildSequence ψ.toMonoidHom n FreeProfinite.of i).trans
      (congrArg (fun w => wildSequence n w i) hv)
  refine ProPResidual.lift p (wild n) (relators p f n s g β a b) ψ ?_ ?_
  · intro r hmem
    rcases Set.mem_insert_iff.mp hmem with hmem | hmem
    · subst r
      calc
        ψ (freeTameRelator p f n) = TamePresentation.relator (p ^ f)
            (ψ (FreeProfinite.of (Sum.inl .frobenius)))
            (ψ (FreeProfinite.of (Sum.inl .inertia))) :=
          TamePresentation.map_relator ψ.toMonoidHom (p ^ f) _ _
        _ = 1 := by
          change TamePresentation.relator (p ^ f)
            (FreeProfinite.lift v (FreeProfinite.of (Sum.inl .frobenius)))
            (FreeProfinite.lift v (FreeProfinite.of (Sum.inl .inertia))) = 1
          rw [FreeProfinite.lift_of, FreeProfinite.lift_of]
          exact ht
    · obtain rfl := Set.mem_singleton_iff.mp hmem
      rw [freeWildRelator, map_wildRelator, hseq]
      simpa only [ψ, FreeProfinite.lift_of] using hr
  · have hImage : ψ '' wild n =
        Set.range (fun i : Fin (n + 1) => v (Sum.inr i)) := by
      rw [wild, ← Set.range_comp]
      simp only [Function.comp_def, ψ, FreeProfinite.lift_of]
    rw [hImage]
    exact hw

/-- The induced map has the prescribed value at each tame or wild generator. -/
@[simp] theorem lift_generator (v : Generator n → G)
    (ht : TamePresentation.relator (p ^ f) (v (Sum.inl .frobenius))
      (v (Sum.inl .inertia)) = 1)
    (hr : wildRelator p f n s g β a b (v (Sum.inl .frobenius))
      (v (Sum.inl .inertia)) (wildSequence n v) = 1)
    (hw : ProC.HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (Set.range (fun i : Fin (n + 1) => v (Sum.inr i)))))
    (i : Generator n) :
    lift p f n s g β a b v ht hr hw (generator p f n s g β a b i) = v i := by
  rw [generator, lift, ProPResidual.lift_mk, FreeProfinite.lift_of]

/-- Continuous homomorphisms from the full model are determined by its marked generators. -/
theorem hom_ext {H : Type*} [Group H] [TopologicalSpace H] [T2Space H]
    {φ ψ : Carrier p f n s g β a b →ₜ* H}
    (hφψ : ∀ i, φ (generator p f n s g β a b i) = ψ (generator p f n s g β a b i)) :
    φ = ψ := by
  apply continuousMonoidHom_ext_of_topologicallyGenerates
    (topologicallyGenerates_range_generator p f n s g β a b)
  rintro _ ⟨i, rfl⟩
  exact hφψ i

end JannsenWingberg.FiniteExtensionModel
