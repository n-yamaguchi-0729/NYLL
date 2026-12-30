/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.InvertibleGenericUnitSections
public import Nyll.EtaleCohomology.Classical.ZariskiLifts

/-!
# Local lifts and transition units of an invertible module

The rational representative of a frame lifts its class in the quotient
by regular units. The difference of two lifts is the image of the actual
transition unit. Only the latter needs to be pulled back.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open Scheme.Modules EtaleCohomology.Classical

namespace EtaleCohomology

variable {X : Scheme.{u}}

/-- An invertible regular function, as a section of the étale sheaf of units. -/
def regularOpenUnit (U : X.Opens) (a : (Γ(X, U) : Type u)ˣ) :
    openSections (etaleMultiplicativeGroupSheaf X) U :=
  Additive.ofMul (Units.map U.topIso.inv.hom.toMonoidHom a)

variable [IsIntegral X] {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)

/-- The lift given by a frame, before passing to the quotient by units. -/
def invertibleFrameLift (U : X.Opens) [Nonempty U] (s : Γ(M, U)) (hs : IsFrameOn s U) :
    openSections (etaleGenericUnitShortComplex X).X₂ U :=
  rationalUnitDirectImageSection (X.fromSpecStalk (genericPoint X)) ((opensToEtale X).obj U)
    (Additive.ofMul (hM.frameRationalUnit U s hs))

/-- The frame represents the degree-zero class on its domain of definition. -/
theorem invertibleFrameLift_class (U : X.Opens) [Nonempty U] (s : Γ(M, U))
    (hs : IsFrameOn s U) :
    onOpen (etaleGenericUnitShortComplex X).g U (invertibleFrameLift hM U s hs) =
      evaluateOpen (etaleGenericUnitQuotient X) U (invertibleModuleGenericUnitH0 hM) :=
  (invertibleModuleGenericUnitH0_section hM U s hs).symm

/-- The lift of a restricted frame is the restriction of its lift. -/
theorem invertibleFrameLift_restrict {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ U) (s : Γ(M, U)) (hs : IsFrameOn s U) :
    restrictOpen (etaleGenericUnitShortComplex X).X₂ h (invertibleFrameLift hM U s hs) =
      invertibleFrameLift hM V (M.presheaf.map (homOfLE h).op s) ((hs.map (homOfLE h)).mono h) := by
  unfold invertibleFrameLift
  rw [hM.frameRationalUnit_restrict]
  exact rationalUnitDirectImageSection_naturality (X.fromSpecStalk (genericPoint X))
    _ _ ((opensToEtale X).map (homOfLE h)) _

/-- A transition unit measures the difference of two rational lifts. -/
theorem invertibleFrameLift_sub (U : X.Opens) [Nonempty U] (s t : Γ(M, U))
    (hs : IsFrameOn s U) (ht : IsFrameOn t U)
    (a : (Γ(X, U) : Type u)ˣ) (ha : a.val • t = s) :
    onOpen (etaleGenericUnitShortComplex X).f U (regularOpenUnit U a) =
      invertibleFrameLift hM U s hs - invertibleFrameLift hM U t ht := by
  rw [eq_sub_iff_add_eq]
  unfold invertibleFrameLift
  rw [hM.frameRationalUnit_of_unit_smul U t s ht hs a ha]
  let V := (opensToEtale X).obj U
  let j := X.fromSpecStalk (genericPoint X)
  let r := ((Scheme.ΓSpecIso X.functionField).inv ≫ (pullback.snd V.hom j).appTop).hom
  let m := Units.map r.toMonoidHom
  refine (congrArg (· + rationalUnitDirectImageSection j V
    (Additive.ofMul (hM.frameRationalUnit U t ht)))
      (genericPointRationalUnitDirectImage_of_open_unit X U a).symm).trans ?_
  exact congrArg Additive.ofMul (map_mul m
    (Units.map (X.germToFunctionField U).hom.toMonoidHom a) (hM.frameRationalUnit U t ht)).symm

end EtaleCohomology
