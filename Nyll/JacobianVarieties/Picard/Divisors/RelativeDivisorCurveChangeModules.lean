/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.Pullback
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.SchemeTheory.Sheaves.IdealSheafModule
public import Mathlib.Util.WithWeakNamespace
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealModuleTensorInvModuleIso

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPullback
import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcGluing
import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackFoldrTwistIso

/-!
# Pullback of point-divisor modules along a closed curve immersion

The pullback of a graph along a closed curve immersion identifies the inverse
image of its ideal. The comparison morphisms for invertible ideals then
identify the pulled-back ideal module and inverse ideal module.
-/

@[expose] public section

section ProofImplementation

namespace JacobianVarieties.Picard.Proofs.PointIdealPullback
universe u


open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.RelPicard
open _root_.NeronModelInfra


noncomputable section

namespace Ws50Restrict

section squares
variable {R : Type u} [CommRing R] {X C : Scheme.{u}}
  {x : X ⟶ Spec (CommRingCat.of R)}
  {c : C ⟶ Spec (CommRingCat.of R)}
  (i : C ⟶ X) (hi : i ≫ x = c)

theorem isPullback_graphOver [IsSeparated x] [IsSeparated c] [Mono i] {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R))
    (d : T ⟶ C) (hd : d ≫ c = t) (hdi : (d ≫ i) ≫ x = t) :
    IsPullback (graphOver c d hd) (𝟙 T) (curveChange i hi t) (graphOver x (d ≫ i) hdi) := by
  have h : IsPullback (curveChange i hi t) (pullback.fst c t) (pullback.fst x t) i :=
    (IsPullback.fst_pullbackMap_of_comp_eq x c t i hi).flip
  have : Mono (curveChange i hi t) := h.mono_fst_of_mono
  refine IsPullback.of_vert_isIso_mono ⟨?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, h.w, ← Category.assoc, graphOver_fst, Category.id_comp, graphOver_fst]
  · rw [Category.assoc, curveChange_snd, graphOver_snd, Category.id_comp, graphOver_snd]

end squares

end Ws50Restrict

end

open Ws50Restrict in
with_weak_namespace _root_.AlgebraicGeometry.RelEffCartierDiv
theorem nonempty_curveChange_ofPoint_modules_iso_of_isInvertible
    {R : Type u} [CommRing R] {X C : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of R))
    (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated x] [IsSeparated c]
    (i : C ⟶ X) [IsClosedImmersion i] (hi : i ≫ x = c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (d : T ⟶ C) (hd : d ≫ c = t)
    (hC : (RelEffCartierDiv.ofPoint c d hd).I.IsInvertible)
    (hX : (RelEffCartierDiv.ofPoint (g := t) x (d ≫ i)
      (by rw [Category.assoc, hi, hd])).I.IsInvertible) :
    Nonempty ((Scheme.Modules.pullback (curveChange i hi t)).obj
        (RelEffCartierDiv.ofPoint (g := t) x (d ≫ i)
          (by rw [Category.assoc, hi, hd])).lineBundle ≅
      (RelEffCartierDiv.ofPoint c d hd).lineBundle) ∧
    Nonempty ((Scheme.Modules.pullback (curveChange i hi t)).obj
        (RelEffCartierDiv.ofPoint (g := t) x (d ≫ i)
          (by rw [Category.assoc, hi, hd])).idealModule ≅
      (RelEffCartierDiv.ofPoint c d hd).idealModule) := by
  let Φ := curveChange i hi t
  let Kx := (RelEffCartierDiv.ofPoint x (d ≫ i) (by rw [Category.assoc, hi, hd])).I
  let Kc := (RelEffCartierDiv.ofPoint c d hd).I
  have hcomap : Kx.comap Φ = Kc := by
    dsimp only [Kx, Kc, Φ]
    rw [RelEffCartierDiv.ofPoint_I, RelEffCartierDiv.ofPoint_I]
    exact (Stacks.Hilbert.ker_of_isPullback
      (isPullback_graphOver i hi t d hd (by rw [Category.assoc, hi, hd]))).symm
  exact Scheme.Modules.TwistComparison.both Φ hX hC hcomap

end JacobianVarieties.Picard.Proofs.PointIdealPullback
end ProofImplementation
