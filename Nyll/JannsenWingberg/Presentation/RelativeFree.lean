/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Presentation.Model

/-! # The relative free group and its single additional relator -/

@[expose] public section

noncomputable section

namespace JannsenWingberg.Model

open ProCGroups ProCGroups.Presentations ProCGroups.Generation

variable (p : ℕ) [Fact p.Prime]

/-- The relative free group imposes the tame relation and the pro-`p` wild condition. -/
abbrev RelativeFree : Type := ProPResidual.Quotient p wild {freeTameRelator p}

local notation "ρ" => ProPResidual.mk p wild {freeTameRelator p}

/-- The images in the relative free group of the four marked generators. -/
def relativeGenerator (i : Generator) : RelativeFree p := ρ (FreeProfinite.of i)

/-- The relative generators satisfy the tame relation. -/
theorem relativeGenerator_tame_relation :
    TamePresentation.relator p (relativeGenerator p .frobenius)
      (relativeGenerator p .inertia) = 1 :=
  (TamePresentation.map_relator (ρ).toMonoidHom p _ _).symm.trans
    (ProPResidual.mk_relator p wild {freeTameRelator p} (Set.mem_singleton _))

/-- The tame subgroup of the relative free group, marked by its two tame generators. -/
def relativeTameSection : TamePresentation.Carrier p →ₜ* RelativeFree p :=
  TamePresentation.lift p (relativeGenerator p .frobenius) (relativeGenerator p .inertia)
    ((TamePresentation.relator_eq_one_iff p _ _).mp (relativeGenerator_tame_relation p))

/-- The tame subgroup inherits the marked Frobenius. -/
@[simp] theorem relativeTameSection_sigma :
    relativeTameSection p (TamePresentation.sigma p) = relativeGenerator p .frobenius :=
  TamePresentation.lift_sigma p _ _ _

/-- The tame subgroup inherits the marked inertia generator. -/
@[simp] theorem relativeTameSection_tau :
    relativeTameSection p (TamePresentation.tau p) = relativeGenerator p .inertia :=
  TamePresentation.lift_tau p _ _ _

/-- Continuous homomorphisms out of the relative free group are determined by its generators. -/
theorem relativeHom_ext {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    {f g : RelativeFree p →ₜ* G} (h : ∀ i, f (relativeGenerator p i) = g (relativeGenerator p i)) :
    f = g := by
  apply continuousMonoidHom_ext_of_topologicallyGenerates
  · change TopologicallyGenerates (Set.range ((ρ) ∘ (FreeProfinite.of : Generator → Free)))
    rw [Set.range_comp]
    exact topologicallyGenerates_image_of_continuousMonoidHom_surjective (ρ)
      (ProPResidual.mk_surjective p wild {freeTameRelator p})
      (FreeProfinite.topologicallyGenerates_range_of Generator)
  · rintro _ ⟨i, rfl⟩
    exact h i

section Lift

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A tuple satisfying the tame relation and the pro-`p` condition extends through the
relative free group. -/
def relativeLift (g : Generator → G)
    (ht : TamePresentation.relator p (g .frobenius) (g .inertia) = 1)
    (hw : ProC.HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure {g .wildZero, g .wildOne})) : RelativeFree p →ₜ* G := by
  let f := FreeProfinite.lift g
  apply ProPResidual.lift p wild {freeTameRelator p} f
  · intro r hr
    obtain rfl := Set.mem_singleton_iff.mp hr
    change f (TamePresentation.relator p (FreeProfinite.of .frobenius)
      (FreeProfinite.of .inertia)) = 1
    rw [show f (TamePresentation.relator p (FreeProfinite.of .frobenius)
      (FreeProfinite.of .inertia)) = TamePresentation.relator p (f (FreeProfinite.of .frobenius))
        (f (FreeProfinite.of .inertia)) from TamePresentation.map_relator f.toMonoidHom p _ _]
    simpa only [f, FreeProfinite.lift_of] using ht
  · have hImage : f '' wild = {g .wildZero, g .wildOne} := by
      change f '' {FreeProfinite.of .wildZero, FreeProfinite.of .wildOne} = _
      rw [Set.image_pair]
      simp only [f, FreeProfinite.lift_of]
    rw [hImage]
    exact hw

/-- The relative lift has the requested values on the marked generators. -/
@[simp] theorem relativeLift_generator (g : Generator → G)
    (ht : TamePresentation.relator p (g .frobenius) (g .inertia) = 1)
    (hw : ProC.HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure {g .wildZero, g .wildOne})) (i : Generator) :
    relativeLift p g ht hw (relativeGenerator p i) = g i := by
  rw [relativeGenerator, relativeLift, ProPResidual.lift_mk, FreeProfinite.lift_of]

end Lift

/-- The projection that imposes the single extra wild relation. -/
def fromRelativeFree (h : ℤ_[p]ˣ) : RelativeFree p →ₜ* Carrier p h :=
  ProCGroups.QuotientGroup.mapContinuousMonoidHom (ContinuousMonoidHom.id Free) <| by
    change ProPResidual.kernel p wild {freeTameRelator p} ≤
      ProPResidual.kernel p wild (relators p h)
    unfold ProPResidual.kernel
    apply closedNormalClosure_le_closed_normal (closedNormalClosure_isClosed _)
    exact (Set.union_subset_union (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      le_rfl).trans (subset_closedNormalClosure _)

/-- On the original generators the new projection is the original model projection. -/
theorem fromRelativeFree_mk (h : ℤ_[p]ˣ) (f : Free) :
    fromRelativeFree p h (ρ f) = ProPResidual.mk p wild (relators p h) f := rfl

/-- Imposing the wild relation is surjective. -/
theorem fromRelativeFree_surjective (h : ℤ_[p]ˣ) :
    Function.Surjective (fromRelativeFree p h) := by
  intro g
  obtain ⟨f, rfl⟩ := ProPResidual.mk_surjective p wild (relators p h) g
  exact ⟨ρ f, rfl⟩

/-- The kernel of the projection to the model is exactly the closed normal closure
of the image of the one wild relator in the relative free group. -/
theorem fromRelativeFree_ker (h : ℤ_[p]ˣ) :
    (fromRelativeFree p h).toMonoidHom.ker =
      closedNormalClosure {ρ (freeWildRelator p h)} := by
  let N := closedNormalClosure ({ρ (freeWildRelator p h)} : Set (RelativeFree p))
  have hNormal : N.Normal := inferInstanceAs
    ((closedNormalClosure ({ρ (freeWildRelator p h)} : Set (RelativeFree p))).Normal)
  have hN : IsClosed (N : Set (RelativeFree p)) := closedNormalClosure_isClosed _
  apply le_antisymm
  · intro x hx
    obtain ⟨f, rfl⟩ := ProPResidual.mk_surjective p wild {freeTameRelator p} x
    have hf : f ∈ ProPResidual.kernel p wild (relators p h) :=
      (QuotientGroup.eq_one_iff (N := ProPResidual.kernel p wild (relators p h)) f).mp
        (MonoidHom.mem_ker.mp hx)
    have hK : ProPResidual.kernel p wild (relators p h) ≤ N.comap (ρ).toMonoidHom := by
      unfold ProPResidual.kernel
      refine @closedNormalClosure_le_closed_normal _ _ _ _ _ (N.comap (ρ).toMonoidHom)
        (hNormal.comap (ρ).toMonoidHom) (hN.preimage (ρ).continuous_toFun) ?_
      intro y hy
      change ρ y ∈ N
      rcases hy with hy | hy
      · rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact (ProPResidual.mk_relator p wild {freeTameRelator p}
            (Set.mem_singleton _)).symm ▸ N.one_mem
        · obtain rfl := Set.mem_singleton_iff.mp hy
          exact subset_closedNormalClosure _ (Set.mem_singleton _)
      · have hy' : y ∈ ProPResidual.kernel p wild {freeTameRelator p} :=
          subset_closedNormalClosure _ (Or.inr hy)
        have hy1 : ρ y = 1 :=
          (QuotientGroup.eq_one_iff (N := ProPResidual.kernel p wild {freeTameRelator p}) y).mpr hy'
        exact hy1.symm ▸ N.one_mem
    exact hK hf
  · apply closedNormalClosure_le_closed_normal (ContinuousMonoidHom.isClosed_ker
      (fromRelativeFree p h))
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    apply MonoidHom.mem_ker.mpr
    change ProPResidual.mk p wild (relators p h) (freeWildRelator p h) = 1
    exact ProPResidual.mk_relator p wild (relators p h)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))

end JannsenWingberg.Model

end
