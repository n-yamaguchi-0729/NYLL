/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

public import Nyll.SchemeTheory.GroupSchemes.SplitTorus

/-! # Products of roots of unity in the split torus

A character homomorphism acts in every coordinate. Taking spectra then
reverses its direction. The torus itself comes from the Hopf algebra model.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace AlgebraicGeometry.SplitTorus

variable (S : Type u) [CommRing S]

/-- Diagonalizable scheme associated to a character group. -/
abbrev diagonal (M : Type) [AddCommGroup M] :=
  Spec (CommRingCat.of (AddMonoidAlgebra S M))

/-- Map of diagonalizable schemes induced coordinatewise on characters. -/
abbrev characters {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (t : ℕ) (f : M →+ N) : diagonal S (Fin t → N) ⟶ diagonal S (Fin t → M) :=
  let g : (Fin t → M) →+ (Fin t → N) :=
    { toFun := fun v i => f (v i)
      map_zero' := funext fun _ => map_zero f
      map_add' := fun v w => funext fun i => map_add f (v i) (w i) }
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom S g))

/-- Coordinate algebra of the split torus. -/
abbrev torusCoord (t : ℕ) := GroupSchemes.splitTorusAlgebra S t
/-- Underlying scheme of the split torus. -/
abbrev torusScheme (t : ℕ) := (GroupSchemes.splitTorus S t).X.left
/-- Structure morphism of the split torus. -/
abbrev torusStr (t : ℕ) := (GroupSchemes.splitTorus S t).X.hom

/-- Coordinate algebra of a product of roots of unity. -/
abbrev muCoord (t m : ℕ) := AddMonoidAlgebra S (Fin t → ZMod m)
/-- Scheme of tuples of roots of unity. -/
abbrev muScheme (t m : ℕ) := diagonal S (Fin t → ZMod m)
/-- Structure morphism of the roots of unity. -/
abbrev muStr (t m : ℕ) : muScheme S t m ⟶ Spec (CommRingCat.of S) :=
  Spec.algebraMap S (muCoord S t m)

/-- Inclusion of roots of unity into the torus. -/
abbrev muToTorus (t m : ℕ) : muScheme S t m ⟶ torusScheme S t :=
  characters S t (Int.castAddHom (ZMod m))

/-- Inclusion of roots of unity along divisibility. -/
abbrev muIncl (t : ℕ) {m m' : ℕ} (h : m ∣ m') : muScheme S t m ⟶ muScheme S t m' :=
  characters S t (ZMod.castHom h (ZMod m)).toAddMonoidHom

section
variable {S} {S' : Type u} [CommRing S']

/-- Change of coefficients on the group algebra. -/
abbrev coefficients (M : Type) [AddCommGroup M] (f : S →+* S') :
    diagonal S' M ⟶ diagonal S M :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom M f))

/-- Change of base for the roots of unity. -/
abbrev muBaseChange (φ : S →+* S') (t m : ℕ) : muScheme S' t m ⟶ muScheme S t m :=
  coefficients (Fin t → ZMod m) φ

/-- Change of base for the torus. -/
abbrev torusBaseChange (φ : S →+* S') (t : ℕ) : torusScheme S' t ⟶ torusScheme S t :=
  coefficients (Fin t → ℤ) φ
end

/-- Point of an affine scheme associated to an algebra map. -/
def algebraPoint {A B : Type u} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    (f : A →ₐ[S] B) : SchemeHomOver (Spec.algebraMap S B) (Spec.algebraMap S A) :=
  ⟨Spec.map (CommRingCat.ofHom f.toRingHom), by
    unfold Spec.algebraMap
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g : S →+* B => Spec.map (CommRingCat.ofHom g)) f.comp_algebraMap⟩

/-- Rational point associated to an algebra map. -/
def rationalAlgebraPoint {A : Type u} [CommRing A] [Algebra S A] (f : A →ₐ[S] S) :
    SchemeHomOver (𝟙 _) (Spec.algebraMap S A) :=
  SchemeHomOver.castBase (by
    change Spec.map (CommRingCat.ofHom (RingHom.id S)) = _
    rw [CommRingCat.ofHom_id, Spec.map_id]) (algebraPoint S f)

/-- Point of the group of roots of unity. -/
def muPt (S' : Type u) [CommRing S'] [Algebra S S'] (t m : ℕ)
    (χ : muCoord S t m →ₐ[S] S') : SchemeHomOver (Spec.algebraMap S S') (muStr S t m) :=
  algebraPoint S χ

/-- Point of the split torus. -/
def torusPt (S' : Type u) [CommRing S'] [Algebra S S'] (t : ℕ)
    (χ : torusCoord S t →ₐ[S] S') : SchemeHomOver (Spec.algebraMap S S') (torusStr S t) :=
  algebraPoint S χ

/-- Rational point of the split torus. -/
def torusPtId (t : ℕ) (χ : torusCoord S t →ₐ[S] S) : SchemeHomOver (𝟙 _) (torusStr S t) :=
  rationalAlgebraPoint S χ

/-- Rational point of the group of roots of unity. -/
def muPtId (t m : ℕ) (χ : muCoord S t m →ₐ[S] S) : SchemeHomOver (𝟙 _) (muStr S t m) :=
  rationalAlgebraPoint S χ

end AlgebraicGeometry.SplitTorus
end
