/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Pi
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor

/-! # Local frames and linear readings of Picard deformations

A chart carries a frame, its reduction and a correcting scalar. Evaluating
the resulting edge discrepancy against the dual gives the additive cochain.
-/

@[expose] public noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace Scheme.Modules

variable {Y : Scheme.{u}}

section Scalar

variable (W : Y.Opens)
  (e : @Iso W.toScheme.Modules _ (SheafOfModules.unit W.toScheme.ringCatSheaf)
    (SheafOfModules.unit W.toScheme.ringCatSheaf))

/-- The induced endomorphism on global sections of the open subscheme. -/
def unitAutSectionValue (x : Γ(W.toScheme, ⊤)) : Γ(W.toScheme, ⊤) :=
  (e.hom.val.app (op ⊤)).hom x

/-- In the ambient sheaf the scalar of a frame change is the image of one. -/
def unitAutSection : Γ(Y, W) := W.topIso.hom.hom (unitAutSectionValue W e 1)

end Scalar

/-- Transport a frame along a commutative triangle. -/
def restrictTrivialisation {V B : Scheme.{u}} (𝓜 : Y.Modules)
    (ι : V ⟶ Y) (j : B ⟶ Y) (k : B ⟶ V) (e : k ≫ ι = j)
    (τ : (Scheme.Modules.pullback ι).obj 𝓜 ≅ SheafOfModules.unit V.ringCatSheaf) :
    (Scheme.Modules.pullback j).obj 𝓜 ≅ SheafOfModules.unit B.ringCatSheaf :=
  let frame := (Scheme.Modules.pullback k).mapIso τ ≪≫ pullbackUnitIso k
  ((pullbackCongr e).app 𝓜).symm ≪≫ ((pullbackComp k ι).app 𝓜).symm ≪≫ frame

/-- Comparison from iterated restriction to direct restriction. -/
def restrictPullbackIsoOfLE (𝓜 : Y.Modules) {W W' : Y.Opens} (h' : W' ≤ W) :
    (Scheme.Modules.pullback (Y.homOfLE h')).obj ((Scheme.Modules.pullback W.ι).obj 𝓜) ≅
      (Scheme.Modules.pullback W'.ι).obj 𝓜 :=
  (pullbackComp (Y.homOfLE h') W.ι).app 𝓜 ≪≫ (pullbackCongr (Y.homOfLE_ι h')).app 𝓜

/-- A local frame on each chart, without compatibility on intersections. -/
abbrev CechTrivialisation (𝒱 : Y.OrderedAffineCover) (𝓜 : Y.Modules) : Type u :=
  ∀ a, (Scheme.Modules.pullback (𝒱.U a).ι).obj 𝓜 ≅ SheafOfModules.unit (𝒱.U a).toScheme.ringCatSheaf

namespace CechTrivialisation

variable {𝒱 : Y.OrderedAffineCover} {𝓜 : Y.Modules}

/-- Restrict a chosen cover trivialisation to a smaller open subscheme using the pullback
composition and unit isomorphisms. -/
def restrict (τ : CechTrivialisation 𝒱 𝓜) {a : 𝒱.ι} {W : Y.Opens} (h : W ≤ 𝒱.U a) :
    (Scheme.Modules.pullback W.ι).obj 𝓜 ≅ SheafOfModules.unit ((W : Scheme.{u})).ringCatSheaf :=
  restrictTrivialisation 𝓜 (𝒱.U a).ι W.ι (Y.homOfLE h) (Y.homOfLE_ι h) (τ a)

/-- The transition section between two cover trivialisations on a common smaller open. -/
def transitionSection (τ : CechTrivialisation 𝒱 𝓜) (W : Y.Opens) (a b : 𝒱.ι)
    (ha : W ≤ 𝒱.U a) (hb : W ≤ 𝒱.U b) : Γ(Y, W) :=
  unitAutSection W ((τ.restrict ha).symm ≪≫ τ.restrict hb)

/-- The section representing the transition automorphism between the two restricted
trivialisations on a cover overlap. -/
def transition (τ : CechTrivialisation 𝒱 𝓜) (s : 𝒱.Idx 1) : Γ(Y, 𝒱.inter s) :=
  transitionSection τ _ _ _ (𝒱.inter_le s 0) (𝒱.inter_le s 1)

/-- Pull back a cover trivialisation along an affine morphism to the inverse-image ordered cover. -/
def comap (τ : CechTrivialisation 𝒱 𝓜) {Y' : Scheme.{u}} (h : Y' ⟶ Y) [IsAffineHom h] :
    CechTrivialisation (𝒱.preimage h) ((Scheme.Modules.pullback h).obj 𝓜) := fun a =>
  let k := h ∣_ 𝒱.U a
  (pullbackComp (h ⁻¹ᵁ 𝒱.U a).ι h).app 𝓜 ≪≫
    (pullbackCongr (morphismRestrict_ι h (𝒱.U a)).symm).app 𝓜 ≪≫
    ((pullbackComp k (𝒱.U a).ι).app 𝓜).symm ≪≫
    (pullback k).mapIso (τ a) ≪≫ pullbackUnitIso k

end CechTrivialisation

end Scheme.Modules

namespace SmallExtension

open Scheme.TwoAffineOpenCover

variable {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
variable (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ιJ : V →ₗ[B₁] B₁)
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁))
variable {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of k)) (i : Xk ⟶ X)

/-- Express a section using the small-extension ideal map and require its fibre readings against
dual vectors to equal the corresponding restricted coefficient sums. -/
def IsFibreReading (U : X.Opens) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (δ : Γ(X, U))
    (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W) : Prop :=
  let : Algebra B₁ Γ(X, U) := algebraOfHom f U
  ∃ (n : ℕ) (v : Fin n → V) (coeff : Fin n → Γ(X, U)),
    (∑ j, algebraMap B₁ Γ(X, U) (ιJ (v j)) * coeff j) = δ ∧
    ∀ ξ, w ξ = ∑ j, ξ (v j) • (OModulePresheaf.unit fk).res hW
      (show (OModulePresheaf.unit fk).obj (i ⁻¹ᵁ U) from (i.app U).hom (coeff j))

variable {X₀ : Scheme.{u}} (g : X₀ ⟶ X) [IsAffineHom g] [IsAffineHom i]
variable (𝒰 : X.OrderedAffineCover)

/-- The two vertex scalars cancel, and their action on the transition
    produces the specified fibre reading on each edge. -/
def IsPicDeformationCocycle (M : X.Modules)
    (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).cochain (𝒰.preimage i) 1) : Prop :=
  let K := 𝒰.preimage i
  let L := 𝒰.preimage g
  let frame : Scheme.Modules.CechTrivialisation L ((Scheme.Modules.pullback g).obj M) :=
    fun a => (Scheme.Modules.pullback (L.U a).ι).mapIso φ₀ ≪≫ Scheme.Modules.pullbackUnitIso
      (L.U a).ι
  let edge (s : 𝒰.Idx 1) (j : Fin 2) := (X.presheaf.map (homOfLE (𝒰.inter_le s j)).op).hom
  ∃ (τ : Scheme.Modules.CechTrivialisation 𝒰 M) (e r : ∀ a, Γ(X, 𝒰.U a)),
    (∀ a, e a * r a = 1) ∧
    (∀ a, (g.app (𝒰.U a)).hom (e a) =
      Scheme.Modules.unitAutSection (L.U a) ((τ.comap g a).symm ≪≫ frame a)) ∧
    ∀ s : 𝒰.Idx 1, IsFibreReading V ιJ f fk i (𝒰.inter s) (K.inter s) (𝒰.preimage_inter i s).le
      (τ.transition s * edge s 0 (r (s.val 0)) * edge s 1 (e (s.val 1)) - 1)
      ((LinearMap.proj (R := k) (φ := fun t : K.Idx 1 => (OModulePresheaf.unit fk).obj (K.inter t))
        s).comp w)

end SmallExtension

end AlgebraicGeometry

end
