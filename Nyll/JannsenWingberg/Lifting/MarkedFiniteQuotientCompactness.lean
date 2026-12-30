/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.LimitPresentation
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Separation
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # Compactness for marked finite quotients

A finite nonempty set of epimorphisms at each quotient suffices to realize a marked
profinite epimorphism. This is the finite-quotient compactness lemma in §11 of
`padic_AbsoluteGalois_Simplification.tex`.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open ProCGroups ProCGroups.ProC ProCGroups.InverseSystems
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

universe u v w

variable {A : Type u} {G : Type v} {T : Type w}
  [Group A] [TopologicalSpace A] [CompactSpace A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G]
  [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [T2Space T] [TotallyDisconnectedSpace T]

/-- The image of an open normal subgroup under the marking. -/
def markedImage (πG : G →ₜ* T) (hπG : Function.Surjective πG)
    (U : OpenNormalSubgroup G) : OpenNormalSubgroup T :=
  OpenNormalSubgroup.map πG
    (ProCGroups.ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 πG hπG) hπG U

/-- The marking induced on a finite quotient of `G`. -/
def quotientMarking (πG : G →ₜ* T) (hπG : Function.Surjective πG)
    (U : OpenNormalSubgroup G) : G ⧸ (U : Subgroup G) →ₜ*
      T ⧸ (markedImage πG hπG U : Subgroup T) :=
  QuotientGroup.mapContinuousMonoidHom πG (fun x hx => ⟨x, hx, rfl⟩)

/-- Continuous epimorphisms to `G/U` commuting with the induced markings. -/
def MarkedEpimorphism (πA : A →ₜ* T) (πG : G →ₜ* T) (hπG : Function.Surjective πG)
    (U : OpenNormalSubgroup G) : Type (max u v) :=
  {f : A →ₜ* G ⧸ (U : Subgroup G) //
    Function.Surjective f ∧ ∀ a,
      quotientMarking πG hπG U (f a) = quotientProj (markedImage πG hπG U) (πA a)}

omit [CompactSpace A] [T2Space G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup T] [CompactSpace T] [TotallyDisconnectedSpace T] in
private theorem marking_transitions (πA : A →ₜ* T) (πG : G →ₜ* T)
    (hπG : Function.Surjective πG) {U V : OpenNormalSubgroup G}
    (hUV : (U : Subgroup G) ≤ V) (f : MarkedEpimorphism πA πG hπG U) (a : A) :
    quotientMarking πG hπG V (OpenNormalSubgroup.transition hUV (f.val a)) =
      quotientProj (markedImage πG hπG V) (πA a) := by
  obtain ⟨g, hg⟩ := OpenNormalSubgroup.quotientProj_surjective U (f.val a)
  have hmark := f.property.2 a
  rw [← hg] at hmark ⊢
  change quotientProj (markedImage πG hπG U) (πG g) = _ at hmark
  change quotientProj (markedImage πG hπG V) (πG g) = _
  have hle : (markedImage πG hπG U : Subgroup T) ≤ markedImage πG hπG V :=
    Subgroup.map_mono hUV
  exact congrArg (OpenNormalSubgroup.transition hle) hmark

/-- Compatible finite marked quotients give a continuous epimorphism over the common target. -/
theorem exists_marked_epimorphism_of_finite_quotient_markings
    (πA : A →ₜ* T) (πG : G →ₜ* T) (hπG : Function.Surjective πG)
    (hfinite : ∀ U, Finite (MarkedEpimorphism πA πG hπG U))
    (hexists : ∀ U, Nonempty (MarkedEpimorphism πA πG hπG U)) :
    ∃ f : A →ₜ* G, Function.Surjective f ∧ πG.comp f = πA := by
  let C := (FiniteGroupClass.allFinite : FiniteGroupClass.{v})
  let I := OrderDual (OpenNormalSubgroupInClass C G)
  let : Nonempty I :=
    ⟨OrderDual.toDual ⟨⊤, inferInstanceAs (Finite (G ⧸ ((⊤ : OpenNormalSubgroup G) :
        Subgroup G)))⟩⟩
  let U (i : I) : OpenNormalSubgroup G := (OrderDual.ofDual i).val
  let S := openNormalSubgroupInClassSystem C G
  let : ∀ i, T2Space (S.X i) := fun i => by
    change T2Space (G ⧸ (U i : Subgroup G))
    infer_instance
  let L (i : I) := MarkedEpimorphism πA πG hπG (U i)
  let : ∀ i, TopologicalSpace (L i) := fun _ => ⊥
  let : ∀ i, DiscreteTopology (L i) := fun _ => ⟨rfl⟩
  let : ∀ i, Finite (L i) := fun i => hfinite (U i)
  let : ∀ i, Nonempty (L i) := fun i => hexists (U i)
  have hle {i j : I} (hij : i ≤ j) : (U j : Subgroup G) ≤ U i := hij
  let F : InverseSystem (I := I) :=
    { X := L
      topologicalSpace := fun i => inferInstanceAs (TopologicalSpace (L i))
      map := fun hij f =>
        ⟨(OpenNormalSubgroup.transition (hle hij)).comp f.val,
          (OpenNormalSubgroup.transition_surjective (hle hij)).comp f.property.1,
          marking_transitions πA πG hπG (hle hij) f⟩
      continuous_map := fun _ => continuous_of_discreteTopology
      map_id := by
        intro i
        funext f
        apply Subtype.ext
        apply ContinuousMonoidHom.ext
        intro a
        obtain ⟨g, hg⟩ := OpenNormalSubgroup.quotientProj_surjective (U i) (f.val a)
        change OpenNormalSubgroup.transition (hle le_rfl) (f.val a) = f.val a
        rw [← hg]
        rfl
      map_comp := by
        intro i j k hij hjk
        funext f
        apply Subtype.ext
        apply ContinuousMonoidHom.ext
        intro a
        obtain ⟨g, hg⟩ := OpenNormalSubgroup.quotientProj_surjective (U k) (f.val a)
        change OpenNormalSubgroup.transition (hle hij)
          (OpenNormalSubgroup.transition (hle hjk) (f.val a)) =
          OpenNormalSubgroup.transition (hle (hij.trans hjk)) (f.val a)
        rw [← hg]
        rfl }
  have hdir : Directed (· ≤ ·) (id : I → I) := by
    intro i j
    let V := U i ⊓ U j
    let k : I := OrderDual.toDual ⟨V, inferInstanceAs (Finite (G ⧸ (V : Subgroup G)))⟩
    refine ⟨k, ?_, ?_⟩
    · change ((U i ⊓ U j : OpenNormalSubgroup G) : Subgroup G) ≤ (U i : Subgroup G)
      exact inf_le_left
    · change ((U i ⊓ U j : OpenNormalSubgroup G) : Subgroup G) ≤ (U j : Subgroup G)
      exact inf_le_right
  obtain ⟨x⟩ := F.nonempty_inverseLimit_of_finite hdir
  let φ (i : I) : A → S.X i := (x.val i).val
  have hφ : S.CompatibleMaps φ := by
    intro i j hij
    funext a
    exact congrArg (fun f : L i => f.val a) (x.property i j hij)
  let fInv : A →ₜ* S.inverseLimit :=
    { toFun := S.inverseLimitLift φ hφ
      map_one' := by
        apply S.ext
        intro i
        exact map_one (x.val i).val
      map_mul' := by
        intro a b
        apply S.ext
        intro i
        exact map_mul (x.val i).val a b
      continuous_toFun := S.continuous_inverseLimitLift φ
        (fun i => (x.val i).val.continuous_toFun) hφ }
  have hfInv : Function.Surjective fInv :=
    S.surjective_inverseLimitLift φ (fun i => (x.val i).val.continuous_toFun) hφ
      (fun i => (x.val i).property.1) hdir
  let e := HasOpenNormalBasisInClass.openNormalSubgroupInClassMulEquivInverseLimit
    (G := G) FiniteGroupClass.allFinite_formation hasOpenNormalBasisInClass_allFinite
  let eInv : S.inverseLimit →ₜ* G := ⟨e.symm.toMonoidHom, e.symm.continuous_toFun⟩
  let f : A →ₜ* G := eInv.comp fInv
  refine ⟨f, e.symm.surjective.comp hfInv, ?_⟩
  apply ContinuousMonoidHom.ext
  intro a
  apply OpenNormalSubgroup.eq_of_forall_quotientProj_eq
  intro J
  let V := OpenNormalSubgroup.comap πG.toMonoidHom πG.continuous_toFun J
  let i : I := OrderDual.toDual ⟨V, inferInstanceAs (Finite (G ⧸ (V : Subgroup G)))⟩
  have hJ : markedImage πG hπG V = J := by
    ext t
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro ht
      obtain ⟨g, rfl⟩ := hπG t
      exact ⟨g, ht, rfl⟩
  have hcoord : quotientProj V (f a) = (x.val i).val a := by
    have hi := HasOpenNormalBasisInClass.openNormalSubgroupInClassMulEquivInverseLimit_projection
      (G := G) FiniteGroupClass.allFinite_formation hasOpenNormalBasisInClass_allFinite i (f a)
    have hfe : e (f a) = fInv a := e.apply_symm_apply (fInv a)
    rw [show HasOpenNormalBasisInClass.openNormalSubgroupInClassMulEquivInverseLimit
      (G := G) FiniteGroupClass.allFinite_formation hasOpenNormalBasisInClass_allFinite = e
      from rfl, hfe] at hi
    exact hi.symm
  have hmark := (x.val i).property.2 a
  change quotientMarking πG hπG V ((x.val i).val a) = _ at hmark
  rw [← hcoord] at hmark
  have hmark' : quotientProj (markedImage πG hπG V) (πG (f a)) =
      quotientProj (markedImage πG hπG V) (πA a) := hmark
  rw [hJ] at hmark'
  exact hmark'

end JannsenWingberg
