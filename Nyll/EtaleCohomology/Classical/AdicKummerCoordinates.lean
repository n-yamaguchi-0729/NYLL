/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.KummerCoordinatesIso
public import Nyll.EtaleCohomology.Classical.KummerCoordinatesTransition
public import Nyll.EtaleCohomology.Classical.RationalAdic

/-!
# The adic Kummer class over an integral coefficient ring

Use the original connecting homomorphisms in the small étale site.
A compatible system of roots turns them into elements of the inverse
limit for the original cyclic coefficient system.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open EtaleCohomology.Classical
open scoped TensorProduct

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

namespace EtaleCohomology.KummerCoordinates

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsDomain R] {ℓ : ℕ} [Fact ℓ.Prime]
  (c : X ⟶ Spec (.of R)) (d : EllPowerCoordinates R ℓ) (hℓ : IsUnit (ℓ : R))

include c hℓ in
omit [IsDomain R] [Fact ℓ.Prime] in
/-- Invertibility on the coefficient ring gives invertibility on the
global sections of the scheme. -/
theorem unit_sections : IsUnit (ℓ : Γ(X, ⊤)) := by
  simpa only [map_natCast] using hℓ.map (scalar c)

/-- The isomorphism in degree two given by the chosen coordinates. -/
def cohomologyEquiv (r : ℕ) :
    finiteLevelCohomology X ℓ r 2 ≃+
      Sheaf.H.{u} (etaleRootsOfUnitySheaf X (ℓ ^ (r + 1))) 2 := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have : IsIso (map c (d.equiv r)) := isIso_map c _
    (by simpa only [Nat.cast_pow] using hℓ.pow (r + 1)) (d.card r)
  exact ((Sheaf.functorH X.smallEtaleTopology 2).mapIso
    (asIso (map c (d.equiv r)))).addCommGroupIsoToAddEquiv

/-- The connecting homomorphism expressed at a single finite level. -/
def finiteBoundary (r : ℕ) (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    finiteLevelCohomology X ℓ r 2 :=
  (cohomologyEquiv c d hℓ r).symm
    (Sheaf.H.δ (etaleKummerComplex_shortExact X
      (pow_pos (Fact.out : ℓ.Prime).pos (r + 1))
      (by simpa only [Nat.cast_pow] using (unit_sections c hℓ).pow (r + 1))) 1 2 rfl a)

/-- Returning to roots of unity recovers the original connecting homomorphism. -/
theorem finiteBoundary_eq (r : ℕ) (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    Sheaf.H.map (map c (d.equiv r)) 2 (finiteBoundary c d hℓ r a) =
      Sheaf.H.δ (etaleKummerComplex_shortExact X
        (pow_pos (Fact.out : ℓ.Prime).pos (r + 1))
        (by simpa only [Nat.cast_pow] using (unit_sections c hℓ).pow (r + 1))) 1 2 rfl a :=
  (cohomologyEquiv c d hℓ r).apply_symm_apply _

private theorem connecting_transition {N n m : ℕ} (he : N = n * m)
    (hN : 0 < N) (hn : 0 < n) (hm : 0 < m)
    (hNX : IsUnit (N : Γ(X, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) (hmX : IsUnit (m : Γ(X, ⊤)))
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    Sheaf.H.map (eqToHom (congrArg (etaleRootsOfUnitySheaf X) he) ≫
      etaleKummerPowerTransition X n m) 2
        (Sheaf.H.δ (etaleKummerComplex_shortExact X hN hNX) 1 2 rfl a) =
      Sheaf.H.δ (etaleKummerComplex_shortExact X hn hnX) 1 2 rfl a := by
  subst N
  rw [eqToHom_refl, Category.id_comp]
  exact etaleKummerPowerTransition_connecting X hn hm hnX hmX 1 a

private theorem cohomology_reduction (r : ℕ) (x : finiteLevelCohomology X ℓ (r + 1) 2) :
    cohomologyEquiv c d hℓ r (finiteLevelReduction X ℓ r 2 x) =
      Sheaf.H.map (ellPowerKummerKernelTransition X ℓ r) 2
        (cohomologyEquiv c d hℓ (r + 1) x) := by
  let H := Sheaf.functorH X.smallEtaleTopology 2
  let ρ := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
    (AddCommGrpCat.ofHom (ellPowerReduction ℓ r))
  let b := map c (d.equiv r)
  let b' := map c (d.equiv (r + 1))
  let t := ellPowerKummerKernelTransition X ℓ r
  have he : ρ ≫ b = b' ≫ t := reduction c d r
  change (H.map ρ ≫ H.map b) x = (H.map b' ≫ H.map t) x
  exact ConcreteCategory.congr_hom
    ((H.map_comp ρ b).symm.trans ((congrArg H.map he).trans (H.map_comp b' t))) x

/-- At all levels, reduction keeps the same unit cohomology class. -/
theorem finiteBoundary_reduction (r : ℕ)
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    finiteLevelReduction X ℓ r 2 (finiteBoundary c d hℓ (r + 1) a) =
      finiteBoundary c d hℓ r a := by
  apply (cohomologyEquiv c d hℓ r).injective
  refine (cohomology_reduction c d hℓ r (finiteBoundary c d hℓ (r + 1) a)).trans ?_
  refine (congrArg (Sheaf.H.map (ellPowerKummerKernelTransition X ℓ r) 2)
    (finiteBoundary_eq c d hℓ (r + 1) a)).trans ?_
  refine Eq.trans ?_ (finiteBoundary_eq c d hℓ r a).symm
  have hp := (Fact.out : ℓ.Prime).pos
  exact connecting_transition (pow_succ ℓ (r + 1))
    (pow_pos hp (r + 1 + 1)) (pow_pos hp (r + 1)) hp
    (by simpa only [Nat.cast_pow] using (unit_sections c hℓ).pow (r + 1 + 1))
    (by simpa only [Nat.cast_pow] using (unit_sections c hℓ).pow (r + 1))
    (unit_sections c hℓ) a

/-- The Kummer class over the model, before extension of scalars. -/
def integralBoundary (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    ellAdicCohomology X ℓ 2 :=
  ⟨fun r => finiteBoundary c d hℓ r a, fun r => finiteBoundary_reduction c d hℓ r a⟩

/-- The Kummer class over the model in rational adic cohomology. -/
def rationalBoundary (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) :
    rationalEllAdicCohomology ℓ X 2 :=
  (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] integralBoundary c d hℓ a

end EtaleCohomology.KummerCoordinates
