/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerComparison
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Mathlib.RingTheory.GradedAlgebra.Basic

public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra

/-! # Global sections as a graded algebra

Each degree is identified by a linear equivalence. Products and the identity
are specified on the actual tensor powers of the sheaf.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.GradedOAlgebra

variable {S : Type u} [CommRing S] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of S)) (L : X.Modules)

/-- Evaluate the Stacks section map on the whole scheme. -/
def baseScalar (s : S) : Γ(X, ⊤) := (f.sectionsRingMap ⊤).hom s

namespace SectionRingConstruction

/-- The structure homomorphism to global sections. -/
def baseHom : S →+* Γ(X, ⊤) := (f.sectionsRingMap ⊤).hom

/-- Restrict scalars on the global sections to the given affine base. -/
def Sec (n : ℕ) : ModuleCat S :=
  (ModuleCat.restrictScalars (baseHom f)).obj (ModuleCat.of Γ(X, ⊤) Γ(L.tensorPow n, ⊤))

/-- Pairing in the summand indexed by the sum of the two degrees. -/
def mulSec {m n : ℕ} (a : Sec f L m) (b : Sec f L n) : Sec f L (m + n) :=
  (tensorPowAdd L m n).hom.app ⊤ (tensorSections (L := L.tensorPow m) (M := L.tensorPow n) a b)

end SectionRingConstruction

open SectionRingConstruction

variable (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤))

/-- A graded presentation of the global sections of the powers of `L`. -/
structure IsSectionRing : Prop where
  /-- Realize the graded pieces as spaces of sections. -/
  realization : ∀ n, ∃ e : 𝓡 n ≃ₗ[S] Sec f L n, ∀ x, e x = ι n x
  /-- The realization preserves the unit. -/
  map_one : ι 0 ⟨1, SetLike.GradedOne.one_mem⟩ = unitSection ⊤
  /-- The realization preserves multiplication. -/
  map_mul : ∀ m n (x : 𝓡 m) (y : 𝓡 n),
    ι (m + n) ⟨x.val * y.val, SetLike.GradedMul.mul_mem x.property y.property⟩ =
      mulSec f L (m := m) (n := n) (ι m x) (ι n y)

namespace IsSectionRing

variable {f L R 𝓡 ι} (h : IsSectionRing f L R 𝓡 ι)
include h

theorem bijective (n : ℕ) : Function.Bijective (ι n) := by
  obtain ⟨e, he⟩ := h.realization n
  rw [← show (⇑e : 𝓡 n → Sec f L n) = ι n from funext he]
  exact e.bijective

theorem map_add (n : ℕ) (x y : 𝓡 n) : ι n (x + y) = ι n x + ι n y := by
  obtain ⟨e, he⟩ := h.realization n
  rw [← he, ← he, ← he]
  exact _root_.map_add e x y

theorem map_smul (n : ℕ) (s : S) (x : 𝓡 n) : ι n (s • x) = baseScalar f s • ι n x := by
  obtain ⟨e, he⟩ := h.realization n
  rw [← he, ← he]
  exact _root_.map_smul e s x

end IsSectionRing
end AlgebraicGeometry.GradedOAlgebra
