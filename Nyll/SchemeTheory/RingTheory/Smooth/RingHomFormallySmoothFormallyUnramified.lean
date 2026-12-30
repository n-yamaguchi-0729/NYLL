/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Etale.Basic
import Mathlib.Tactic.Choose

/-! # Formal étaleness on a directed union of polynomial algebras -/

namespace RingHom

private theorem uniqueSquareZeroLift {R T B : Type} [CommRing R] [CommRing T] [CommRing B]
    (d : R →+* T) (smooth : d.FormallySmooth) (unram : d.FormallyUnramified)
    (I : Ideal B) (sq : I ^ 2 = ⊥) (a : R →+* B) (b : T →+* B ⧸ I)
    (compat : b.comp d = (Ideal.Quotient.mk I).comp a) :
    ∃! l : T →+* B, l.comp d = a ∧ (Ideal.Quotient.mk I).comp l = b := by
  let : Algebra R T := d.toAlgebra
  let : Algebra R B := a.toAlgebra
  have : Algebra.FormallyEtale R T :=
    Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr ⟨unram, smooth⟩
  let g : T →ₐ[R] B ⧸ I := { toRingHom := b, commutes' := RingHom.congr_fun compat }
  obtain ⟨l, hl, uniq⟩ := (Function.bijective_iff_existsUnique _).mp
    (Algebra.FormallyEtale.comp_bijective R T I sq) g
  refine ⟨l.toRingHom, ⟨RingHom.ext fun x => l.commutes x,
    RingHom.ext fun x => DFunLike.congr_fun hl x⟩, ?_⟩
  rintro m ⟨base, red⟩
  let m' : T →ₐ[R] B := { toRingHom := m, commutes' := RingHom.congr_fun base }
  exact congrArg AlgHom.toRingHom (uniq m' (AlgHom.ext fun x => RingHom.congr_fun red x))

private theorem glueOnCover {ι : Type} [Nonempty ι] {T B : Type} [CommRing T] [CommRing B]
    {U : ι → Type} [∀ i, CommRing (U i)] (s : ∀ i, U i →+* T)
    (cover : ∀ x : T, ∃ i y, s i y = x) (l : ∀ i, U i →+* B)
    (agree : ∀ i j x y, s i x = s j y → l i x = l j y)
    (pair : ∀ x y : T, ∃ i u v, s i u = x ∧ s i v = y) :
    ∃ f : T →+* B, ∀ i, f.comp (s i) = l i := by
  choose index rep eq using cover
  let F (x : T) := l (index x) (rep x)
  have onPiece (i : ι) (u : U i) : F (s i u) = l i u := agree _ _ _ _ (eq _)
  obtain ⟨i⟩ := ‹Nonempty ι›
  let f : T →+* B := {
    toFun := F
    map_one' := (congrArg F (map_one (s i)).symm).trans ((onPiece i 1).trans (map_one _))
    map_zero' := (congrArg F (map_zero (s i)).symm).trans ((onPiece i 0).trans (map_zero _))
    map_add' := by
      intro x y
      obtain ⟨j, u, v, rfl, rfl⟩ := pair x y
      rw [← map_add, onPiece, onPiece, onPiece, map_add]
    map_mul' := by
      intro x y
      obtain ⟨j, u, v, rfl, rfl⟩ := pair x y
      rw [← map_mul, onPiece, onPiece, onPiece, map_mul] }
  exact ⟨f, fun j => RingHom.ext (onPiece j)⟩

end RingHom

open Polynomial

/-- Unique lifts on the stages agree on intersections. The induced map on
the union respects the polynomial action because it does so on constants
and on the distinguished indeterminate. -/
public theorem RingHom.formallySmooth_and_formallyUnramified_of_directed_union
    {ι : Type} [Nonempty ι] (r : ι → ι → Prop) (hdir : ∀ i j, ∃ k, r i k ∧ r j k)
    {A S : Type} [CommRing A] [CommRing S]
    (An Sn : ι → Type) [∀ i, CommRing (An i)] [∀ i, CommRing (Sn i)]
    (a : ∀ i, An i →+* A) (s : ∀ i, Sn i →+* S) (hs : ∀ i, Function.Injective (s i))
    (aa : ∀ i j, r i j → (An i →+* An j)) (ss : ∀ i j, r i j → (Sn i →+* Sn j))
    (haa : ∀ i j (h : r i j), (a j).comp (aa i j h) = a i) (hss : ∀ i j (h : r i j), (s j).comp (ss
      i j h) = s i)
    (hcovA : ∀ x : A, ∃ i y, a i y = x) (hcovS : ∀ x : S, ∃ i y, s i y = x)
    (φn : ∀ i, Polynomial (An i) →+* Sn i)
    (hφs : ∀ i, (φn i).FormallySmooth) (hφu : ∀ i, (φn i).FormallyUnramified)
    (hφn : ∀ i j (h : r i j), (ss i j h).comp (φn i) = (φn j).comp (Polynomial.mapRingHom (aa i j
      h)))
    (φ : Polynomial A →+* S) (hφ : ∀ i, (s i).comp (φn i) = φ.comp (Polynomial.mapRingHom (a i))) :
    φ.FormallySmooth ∧ φ.FormallyUnramified := by
  let : Algebra (Polynomial A) S := φ.toAlgebra
  suffices Algebra.FormallyEtale (Polynomial A) S from
    (Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp this).symm
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro B _ _ I sq
  apply (Function.bijective_iff_existsUnique _).mpr
  intro g
  let α := algebraMap (Polynomial A) B
  let c (i : ι) := α.comp (mapRingHom (a i))
  let d (i : ι) := g.toRingHom.comp (s i)
  have stage (i : ι) := RingHom.uniqueSquareZeroLift (φn i) (hφs i) (hφu i)
    I sq (c i) (d i) (by
      unfold d
      rw [RingHom.comp_assoc, hφ]
      exact RingHom.ext fun p => g.commutes (mapRingHom (a i) p))
  choose l base red using fun i => (stage i).exists
  have trans (i j : ι) (h : r i j) : (l j).comp (ss i j h) = l i := by
    refine (stage i).unique ?_ ⟨base i, red i⟩
    constructor
    · rw [RingHom.comp_assoc, hφn, ← RingHom.comp_assoc, base]
      unfold c
      rw [RingHom.comp_assoc, mapRingHom_comp, haa]
    · rw [← RingHom.comp_assoc, red]
      unfold d
      rw [RingHom.comp_assoc, hss]
  have agree (i j : ι) (x : Sn i) (y : Sn j) (e : s i x = s j y) : l i x = l j y := by
    obtain ⟨k, u, v⟩ := hdir i j
    rw [← trans i k u, ← trans j k v, RingHom.comp_apply, RingHom.comp_apply]
    apply congrArg (l k)
    apply hs k
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, hss, hss, e]
  obtain ⟨F, restriction⟩ := RingHom.glueOnCover s hcovS l agree (by
    intro x y
    obtain ⟨i, u, rfl⟩ := hcovS x
    obtain ⟨j, v, rfl⟩ := hcovS y
    obtain ⟨k, hi, hj⟩ := hdir i j
    exact ⟨k, ss i k hi u, ss j k hj v, RingHom.congr_fun (hss i k hi) u,
      RingHom.congr_fun (hss j k hj) v⟩)
  have acts (i : ι) (p : Polynomial (An i)) :
      F (φ (p.map (a i))) = α (p.map (a i)) := by
    have h := RingHom.congr_fun (hφ i) p
    change s i (φn i p) = φ (p.map (a i)) at h
    rw [← h, ← RingHom.comp_apply, restriction]
    exact RingHom.congr_fun (base i) p
  have action : F.comp φ = α := by
    apply Polynomial.ringHom_ext
    · intro x
      obtain ⟨i, y, rfl⟩ := hcovA x
      simpa only [RingHom.comp_apply, Polynomial.map_C] using acts i (C y)
    · obtain ⟨i⟩ := ‹Nonempty ι›
      simpa only [RingHom.comp_apply, Polynomial.map_X] using acts i X
  let lift : S →ₐ[Polynomial A] B := { toRingHom := F, commutes' := RingHom.congr_fun action }
  refine ⟨lift, ?_, ?_⟩
  · apply AlgHom.ext
    intro x
    obtain ⟨i, u, rfl⟩ := hcovS x
    change Ideal.Quotient.mk I (F (s i u)) = g (s i u)
    rw [← RingHom.comp_apply F, restriction]
    exact RingHom.congr_fun (red i) u
  · intro H hH
    apply AlgHom.ext
    intro x
    obtain ⟨i, u, rfl⟩ := hcovS x
    have e : H.toRingHom.comp (s i) = l i := by
      refine (stage i).unique ?_ ⟨base i, red i⟩
      constructor
      · rw [RingHom.comp_assoc, hφ]
        exact RingHom.ext fun p => H.commutes (mapRingHom (a i) p)
      · exact RingHom.ext fun w => DFunLike.congr_fun hH (s i w)
    exact RingHom.congr_fun (e.trans (restriction i).symm) u
