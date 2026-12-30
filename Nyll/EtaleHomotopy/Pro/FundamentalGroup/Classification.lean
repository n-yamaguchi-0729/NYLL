/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.FramedSystem

/-!
# Classification of local systems on a pointed pro-simplicial set

When each stage is connected, local systems with base fiber isomorphic
to a given object correspond to conjugacy classes of representations of
the fundamental pro-group on that object. Both equivalence relations are
tested on a common refinement. See Friedlander, *Étale Homotopy of
Simplicial Schemes*, p. 48.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe w t u s

namespace EtaleHomotopy.ProSSet

variable {A : Type s} [Category.{u} A]
  (P : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌))) (T : A)

/-- Isomorphism classes of local systems whose base fiber is isomorphic to
`T`. The choice of an identification with `T` is forgotten. -/
noncomputable def systemsWithFiber : Set ((systems A).obj (op (unpointed P))) :=
  Set.range (FramedSystem.systemClass (P := P) (T := T))

/-- The base fiber condition can be checked on any representative. -/
theorem systemAt_mem_systemsWithFiber_iff (i : P.I) (L : LocalSystem (P.diagram.obj i).right A) :
    systemAt (unpointed P) i L ∈ systemsWithFiber P T ↔
      Nonempty (L.fiber (baseVertex (P.diagram.obj i)) ≅ T) := by
  constructor
  · rintro ⟨M, h⟩
    obtain ⟨k, a, b, ⟨e⟩⟩ := (systemAt_eq_iff (unpointed P) L M.system).mp h.symm
    let X := (P.diagram.obj k).right
    let x := baseVertex (P.diagram.obj k)
    let φ := ((isLocalSystem X A).ι.mapIso e).app (op (X.elementsMk _ x))
    exact ⟨(L.fiberPullbackIso _ (map_baseVertex (P.diagram.map a))).symm ≪≫
      φ ≪≫ (M.refine b).frame⟩
  · rintro ⟨p⟩
    exact ⟨⟨i, L, p⟩, rfl⟩

variable [hP : ∀ i : P.I, (P.diagram.obj i).right.IsPreconnected]

namespace FramedSystem

variable {P T}

private theorem conjugateHom_iff {G : Type u} [Group G] (ρ σ : G →* Aut T) (α : T ≅ T) :
    GrpCat.ofHom ρ ≫ conjugation α = GrpCat.ofHom σ ↔
      ∀ γ : G, α.conjAut (ρ γ) = σ γ := by
  constructor
  · exact fun h γ ↦ congrArg (fun f : GrpCat.of G ⟶ GrpCat.of (Aut T) ↦ f.hom γ) h
  · exact fun h ↦ GrpCat.ext h

/-- Changing a representative or a frame preserves the conjugacy class.
Conversely, equality of conjugacy classes detects isomorphism after refinement. -/
theorem representationClass_eq_iff (L M : FramedSystem P T) :
    L.representationClass = M.representationClass ↔ L.systemClass = M.systemClass := by
  refine (representationClasses_eq_iff (π₁.obj P) L.representation M.representation).trans ?_
  refine Iff.trans ?_ (systemAt_eq_iff (unpointed P) L.system M.system).symm
  refine exists_congr fun k ↦ exists_congr fun a ↦ exists_congr fun b ↦ ?_
  let _ := hP k
  refine Iff.trans ?_ (LocalSystem.nonempty_iso_iff_conjugate (baseVertex (P.diagram.obj k))
    (L.refine a).system (M.refine b).system (L.refine a).frame (M.refine b).frame).symm
  refine exists_congr fun α ↦ ?_
  rw [← Category.assoc, ← L.representation_refine a, ← M.representation_refine b]
  exact conjugateHom_iff _ _ α

/-- Every conjugacy class is represented by the monodromy of one framed
system, since each homomorphism to a fixed group comes from one stage. -/
theorem representationClass_surjective :
    Function.Surjective (representationClass (P := P) (T := T)) := by
  intro c
  obtain ⟨ρ, rfl⟩ := Quotient.exists_rep c
  obtain ⟨i, f, rfl⟩ := (π₁.obj P).exists_stage ρ
  let _ := hP i
  obtain ⟨L, p, h⟩ := LocalSystem.exists_representationAt (baseVertex (P.diagram.obj i)) f.hom
  let M : FramedSystem P T := ⟨i, L, p⟩
  have e : M.representation = f := GrpCat.hom_ext h
  exact ⟨M, by unfold representationClass; rw [e]⟩

end FramedSystem

/-- Local systems with prescribed base fiber are classified by conjugacy
classes of representations of the fundamental pro-group. -/
noncomputable def systemsWithFiberEquiv :
    systemsWithFiber P T ≃ RepresentationClasses (π₁.obj P) T :=
  Equiv.ofBijective (fun x ↦ (Classical.choose x.property).representationClass) (by
    constructor
    · intro x y h
      exact Subtype.ext ((Classical.choose_spec x.property).symm.trans
        (((FramedSystem.representationClass_eq_iff _ _).mp h).trans
          (Classical.choose_spec y.property)))
    · intro c
      obtain ⟨L, rfl⟩ := FramedSystem.representationClass_surjective c
      let x : systemsWithFiber P T := ⟨L.systemClass, L, rfl⟩
      exact ⟨x, (FramedSystem.representationClass_eq_iff _ L).mpr
        (Classical.choose_spec x.property)⟩)

/-- Compute the classification with any stage and any choice of frame. -/
theorem systemsWithFiberEquiv_apply (L : FramedSystem P T) :
    systemsWithFiberEquiv P T ⟨L.systemClass, L, rfl⟩ = L.representationClass := by
  let x : systemsWithFiber P T := ⟨L.systemClass, L, rfl⟩
  exact (FramedSystem.representationClass_eq_iff _ L).mpr (Classical.choose_spec x.property)

end EtaleHomotopy.ProSSet
