/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisedAbelianScheme
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal

public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product

/-! # The Mumford bundle and the two actions on its factors -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.Polarisation

variable {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (.of S))
  (L : RelativeGroupLaw S f)

/-- Universal element of the represented functor. -/
def idPt : SchemeHomOver f f := ⟨𝟙 _, (schemeHomOverId f).property⟩

/-- The inversion morphism for the relative group law. -/
def negMor : A ⟶ A := Subtype.val (L.inv f (idPt f))

theorem negMor_over : negMor f L ≫ f = f :=
  Subtype.property (L.inv f (idPt f))

/-- Evaluate the group law on the universal pair of points. -/
def addMor : pullback f f ⟶ A :=
  (L.mul (prodStr f f) prodFst prodSnd).val

theorem addMor_over : addMor f L ≫ f = pullback.fst f f ≫ f :=
  (L.mul (prodStr f f) prodFst prodSnd).property

/-- Inversion preserves the bundle up to isomorphism locally on the base. -/
def IsSymmetric (𝓛 : A.Modules) : Prop :=
  let inversion := Scheme.Modules.pullback (negMor f L)
  LocIsoOnBase f (inversion.obj 𝓛) 𝓛

/-- Correct the sum bundle by one dual on each projection. -/
def mumfordBundle (𝓛 : A.Modules) : (pullback f f).Modules :=
  let D := Scheme.Modules.tensorDual 𝓛
  let factor (p : pullback f f ⟶ A) := (Scheme.Modules.pullback p).obj D
  let sum := (Scheme.Modules.pullback (addMor f L)).obj 𝓛
  sum ⊗ (factor (pullback.fst f f) ⊗ factor (pullback.snd f f))

/-- Graph of the second coordinate after base change to a test scheme. -/
def sliceAt {T : Scheme.{u}} {t : T ⟶ Spec (.of S)} (x : SchemeHomOver t f) :
    pullback f t ⟶ pullback f f :=
  pullback.lift (pullback.fst f t) (pullback.snd f t ≫ x.val)
    (pullback.condition.trans ((Category.assoc _ _ _).trans
      (congrArg (pullback.snd f t ≫ ·) x.property)).symm)

/-- The class of the slice vanishes in the relative Picard functor. -/
abbrev vanishesAt (𝓛 : A.Modules) {T : Scheme.{u}} {t : T ⟶ Spec (.of S)}
    (x : SchemeHomOver t f) : Prop :=
  ∀ s : T, ∃ U : T.Opens, s ∈ U ∧
    (let F := Scheme.Modules.pullback ((pullback.snd f t) ⁻¹ᵁ U).ι
     let M := (Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)
     Nonempty (F.obj M ≅ F.obj (𝟙_ _)))

/-- Only the identity section has trivial Mumford slice on every affine test scheme. -/
def KernelTrivial (𝓛 : A.Modules) : Prop :=
  ∀ (R : Type u) [CommRing R] (t : Spec (.of R) ⟶ Spec (.of S)) (x : SchemeHomOver t f),
    vanishesAt f L 𝓛 x → x = L.one t

/-- On affine tests the kernel consists precisely of sections killed by two. -/
def KernelIsTwoTorsion (𝓛 : A.Modules) : Prop :=
  ∀ (R : Type u) [CommRing R] (t : Spec (.of R) ⟶ Spec (.of S)) (x : SchemeHomOver t f),
    vanishesAt f L 𝓛 x ↔ L.mul t x x = L.one t

/-- Moving an endomorphism across the pairing applies its adjoint. -/
def RosatiCompatible (𝓛 : A.Modules) {I : Type v} (ι : I → (A ⟶ A))
    (hι : ∀ b, ι b ≫ f = f) (star : I → I) : Prop :=
  let act (b : I) : SchemeHomOver f f := ⟨ι b, hι b⟩
  let pair (x y : SchemeHomOver (prodStr f f) f) :=
    (Scheme.Modules.pullback (prodPairPt x y).val).obj (mumfordBundle f L 𝓛)
  ∀ b, LocIsoOnBase (prodStr f f)
    (pair prodFst (NeronModelInfra.schemeHomOverComp prodSnd (act b)))
    (pair (NeronModelInfra.schemeHomOverComp prodFst (act (star b))) prodSnd)

end AlgebraicGeometry.Polarisation

end
