/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import StacksFrontier.AlgebraicGeometry.Descent.OpenSubsetFpqc
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcSheafProperty

/-! # Descent of relative divisors along an fpqc morphism -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.Hilbert

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- Compare a supplied kernel pair of schemes to the one chosen in the slice. -/
private theorem compatibleOnSlice {𝒞 S X Y R : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ}
    {gX : X ⟶ S} {gY : Y ⟶ S} {gR : R ⟶ S}
    (p : X ⟶ Y) (hp : p ≫ gY = gX) (s t : R ⟶ X)
    (hs : s ≫ gX = gR) (ht : t ≫ gX = gR) (hR : IsPullback s t p p)
    (D : RelEffCartierDiv f r gX) (hD : D.pullbackAlong s hs = D.pullbackAlong t ht) :
    let a : Over.mk gX ⟶ Over.mk gY := Over.homMk p hp
    baseChange (Over.mk f) (pullback.fst a a) (hilbertEquiv f gX r D) =
      baseChange (Over.mk f) (pullback.snd a a) (hilbertEquiv f gX r D) := by
  intro a
  let u := pullback.fst a a
  let v := pullback.snd a a
  have square : u.left ≫ p = v.left ≫ p :=
    congrArg (fun b : pullback a a ⟶ Over.mk gY => b.left)
      (pullback.condition (f := a) (g := a))
  let l : pullback a a ⟶ Over.mk gR :=
    Over.homMk (hR.lift u.left v.left square) (by
      change hR.lift u.left v.left square ≫ gR = _
      rw [← hs, ← Category.assoc, hR.lift_fst]
      exact Over.w u)
  let i : Over.mk gR ⟶ Over.mk gX := Over.homMk s hs
  let j : Over.mk gR ⟶ Over.mk gX := Over.homMk t ht
  have h₁ : u = l ≫ i := by
    apply Over.OverMorphism.ext
    exact (hR.lift_fst u.left v.left square).symm
  have h₂ : v = l ≫ j := by
    apply Over.OverMorphism.ext
    exact (hR.lift_snd u.left v.left square).symm
  have compat : baseChange (Over.mk f) i (hilbertEquiv f gX r D) =
      baseChange (Over.mk f) j (hilbertEquiv f gX r D) :=
    congrArg (hilbertEquiv f gR r) hD
  change baseChange (Over.mk f) u _ = baseChange (Over.mk f) v _
  rw [h₁, h₂, baseChange_comp, baseChange_comp, compat]

/-- A compatible divisor on an fpqc cover descends uniquely by Stacks Tag 0B95. -/
theorem existsUnique_pullbackAlong_eq_of_fpqc
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ}
    {X Y R : Scheme.{u}} {gX : X ⟶ S} {gY : Y ⟶ S} {gR : R ⟶ S}
    (p : X ⟶ Y) (hp : p ≫ gY = gX) [QuasiCompact p] [Flat p] [Surjective p]
    (s t : R ⟶ X) (hs : s ≫ gX = gR) (ht : t ≫ gX = gR) (hR : IsPullback s t p p)
    (D : RelEffCartierDiv f r gX) (hD : D.pullbackAlong s hs = D.pullbackAlong t ht) :
    ∃! DY : RelEffCartierDiv f r gY, DY.pullbackAlong p hp = D := by
  let a : Over.mk gX ⟶ Over.mk gY := Over.homMk p hp
  obtain ⟨V, hv, unique⟩ := existsUnique_hilbertFamily_of_mem_fpqcPrecoverage (Over.mk f) r
    (T := Over.mk gY) (Y := fun _ : Unit => Over.mk gX) (fun _ => a)
    (ofArrows_unit_mem_fpqcPrecoverage p) (fun _ => hilbertEquiv f gX r D)
    (fun _ _ => compatibleOnSlice p hp s t hs ht hR D hD)
  refine ⟨(hilbertEquiv f gY r).symm V, (hilbertEquiv f gX r).injective (hv ()), ?_⟩
  intro E he
  exact (hilbertEquiv f gY r).injective
    (unique (hilbertEquiv f gY r E) (fun _ => congrArg (hilbertEquiv f gX r) he))

/-- The affine finite flat case used to construct universal families. -/
theorem existsUnique_pullbackAlong_eq_of_isPullback_of_isAffine
    {𝒞 S : Scheme.{u}} [IsAffine 𝒞] [IsAffine S] {f : 𝒞 ⟶ S} {r : ℕ}
    {X Y R : Scheme.{u}} [IsAffine X] [IsAffine Y] {gX : X ⟶ S} {gY : Y ⟶ S} {gR : R ⟶ S}
    (p : X ⟶ Y) (hp : p ≫ gY = gX)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (s t : R ⟶ X) (hs : s ≫ gX = gR) (ht : t ≫ gX = gR) (hR : IsPullback s t p p)
    (D : RelEffCartierDiv f r gX) (hD : D.pullbackAlong s hs = D.pullbackAlong t ht) :
    ∃! DY : RelEffCartierDiv f r gY, DY.pullbackAlong p hp = D :=
  existsUnique_pullbackAlong_eq_of_fpqc p hp s t hs ht hR D hD

end AlgebraicGeometry.RelEffCartierDiv
