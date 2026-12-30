/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.Coordinates
public import Nyll.ModuliOfCurves.Infinitesimal.DualMap

/-!
# Vector fields described by dual number points

A vector field assigns to each `R`-point an `R[ε]`-point reducing to it,
naturally in the test ring. On the affine basis the coefficient of
`ε` is a derivation. We work with all test rings to retain the information
over nonreduced schemes.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory AlgebraicGeometry TrivSqZeroExt

universe u

variable {K R A : CommRingCat.{u}} {X : Scheme.{u}}

/-- An infinitesimal displacement over a fixed affine base. -/
structure AffineVectorField (p : X ⟶ Spec K) where
  /-- The infinitesimal point on each affine test. -/
  point : ∀ {R : CommRingCat.{u}}, (Spec R ⟶ X) → (Spec (dual R) ⟶ X)
  /-- Reduction recovers the given point. -/
  reduced : ∀ {R : CommRingCat.{u}} (q : Spec R ⟶ X), zeroSection R ≫ point q = q
  /-- The base point stays constant. -/
  over : ∀ {R : CommRingCat.{u}} (q : Spec R ⟶ X),
    point q ≫ p = dualNumberToBase R ≫ q ≫ p
  /-- Naturality for any ring homomorphism. -/
  natural : ∀ {R A : CommRingCat.{u}} (f : R ⟶ A) (q : Spec R ⟶ X),
    Spec.map (dualMap f) ≫ point q = point (Spec.map f ≫ q)

namespace AffineVectorField

variable {p : X ⟶ Spec K} (v : AffineVectorField p) {U V : X.Opens}

theorem mem (q : Spec R ⟶ X) (hq : ∀ x, q x ∈ U) : ∀ x, v.point q x ∈ U := by
  intro x
  obtain ⟨y, rfl⟩ := (zeroSection_surjective R).surj x
  change (zeroSection R ≫ v.point q) y ∈ U
  rw [v.reduced]
  exact hq _

/-- The infinitesimal displacement on an affine open, on functions. -/
def chartMap (hU : IsAffineOpen U) : Γ(X, U) ⟶ dual Γ(X, U) :=
  coordinates (v.point hU.fromSpec) (v.mem _ (mem_fromSpec hU))

theorem chartMap_factor (hU : IsAffineOpen U) :
    Spec.map (v.chartMap hU) ≫ hU.fromSpec = v.point hU.fromSpec :=
  coordinates_factor hU _ _

theorem chartMap_fst (hU : IsAffineOpen U) (s : Γ(X, U)) :
    fst ((v.chartMap hU).hom s) = s := by
  have e : v.chartMap hU ≫ CommRingCat.ofHom (fstHom Γ(X, U) Γ(X, U) Γ(X, U)).toRingHom =
      𝟙 _ := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    rw [Spec.map_comp, Category.assoc, v.chartMap_factor, Spec.map_id]
    exact (v.reduced _).trans (Category.id_comp _).symm
  exact congrArg (fun a => a.hom s) e

/-- The coefficient of `ε` on an affine open. -/
def coefficient (hU : IsAffineOpen U) (s : Γ(X, U)) : Γ(X, U) :=
  snd ((v.chartMap hU).hom s)

theorem coefficient_add (hU : IsAffineOpen U) (s t : Γ(X, U)) :
    v.coefficient hU (s + t) = v.coefficient hU s + v.coefficient hU t := by
  rw [coefficient, map_add]
  rfl

theorem coefficient_one (hU : IsAffineOpen U) : v.coefficient hU 1 = 0 := by
  rw [coefficient, map_one]
  rfl

theorem coefficient_mul (hU : IsAffineOpen U) (s t : Γ(X, U)) :
    v.coefficient hU (s * t) = s * v.coefficient hU t + t * v.coefficient hU s := by
  rw [coefficient, map_mul, DualNumber.snd_mul, v.chartMap_fst, v.chartMap_fst,
    mul_comm _ t]
  rfl

theorem chartMap_restrict (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : V ≤ U) :
    v.chartMap hU ≫ dualMap (X.presheaf.map (homOfLE i).op) =
      X.presheaf.map (homOfLE i).op ≫ v.chartMap hV := by
  apply Spec.map_injective
  apply (cancel_mono hU.fromSpec).mp
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    v.chartMap_factor, v.natural, IsAffineOpen.map_fromSpec hU hV, v.chartMap_factor]

theorem coefficient_restrict (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (i : V ≤ U) (s : Γ(X, U)) :
    restrict i (v.coefficient hU s) = v.coefficient hV (restrict i s) :=
  congrArg (fun a : Γ(X, U) ⟶ dual Γ(X, V) => snd (a.hom s)) (v.chartMap_restrict hU hV i)

theorem coefficient_from_base (hU : IsAffineOpen U) (r : Γ(Spec K, ⊤)) :
    v.coefficient hU ((p.appLE ⊤ U le_top).hom r) = 0 := by
  let b := p.appLE ⊤ U le_top
  have hb : Spec.map b ≫ (isAffineOpen_top (Spec K)).fromSpec = hU.fromSpec ≫ p :=
    IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _) hU _
  have e : b ≫ v.chartMap hU =
      b ≫ CommRingCat.ofHom (algebraMap Γ(X, U) (DualNumber Γ(X, U))) := by
    apply Spec.map_injective
    apply (cancel_mono (isAffineOpen_top (Spec K)).fromSpec).mp
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hb,
      ← Category.assoc, v.chartMap_factor, v.over]
    rfl
  exact congrArg (fun a => snd (a.hom r)) e

end AffineVectorField

end Nyll.ModuliOfCurves.Infinitesimal
