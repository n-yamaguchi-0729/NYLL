/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.PullbackFrame
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.Sections.SectionsGluing
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerComparison
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerSectionMaps
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.ProjectiveSpace.BaseChange
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.StandardChartsBaseChange
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafBaseChange
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafCocycle
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafHomogeneousRatios
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafPolynomialSections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.BasicOpenUnionSections

/-!
# Original polynomial sections under coefficient base change

The actual projective chart map sends the ratio `p / X i ^ d` to
the same ratio with the coefficients mapped to the new ring. The
constructed twisting-sheaf comparison sends the original coordinate
section powers to their corresponding powers over the new ring.

Combining those two calculations on every coordinate chart proves
that the original pulled-back polynomial section is precisely the
polynomial section with changed coefficients. This retains the
actual pullback adjunction and the actual twisting-power isomorphism.
-/

open Stacks.AlgebraicGeometry.ProjPolyChart (coeffGradedHom)

@[expose] public section

noncomputable section

universe u

open CategoryTheory HomogeneousLocalization

namespace AlgebraicGeometry.ProjSpace

open Scheme.Modules
open Stacks.Cech (pullbackSections pullbackSections_map pullbackSections_smul)
open Stacks.AlgebraicGeometry.BasicOpenUnion (res_res res_smul)

private def comparisonLocalSection
    {X Y : Scheme.{u}} (f : X ⟶ Y) {L : Y.Modules} {M : X.Modules}
    (e : (Scheme.Modules.pullback f).obj L ≅ M)
    {U : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U) (s : Γ(L, U)) : Γ(M, V) :=
  e.hom.app V (((Scheme.Modules.pullback f).obj L).presheaf.map (homOfLE h).op
    (pullbackSections f L U s))

private theorem comparisonLocalSection_smul
    {X Y : Scheme.{u}} (f : X ⟶ Y) {L : Y.Modules} {M : X.Modules}
    (e : (Scheme.Modules.pullback f).obj L ≅ M)
    {U : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U) (r : Γ(Y, U)) (s : Γ(L, U)) :
    comparisonLocalSection f e h (r • s) =
      (f.appLE U V h).hom r • comparisonLocalSection f e h s := by
  change e.hom.app V
      (((Scheme.Modules.pullback f).obj L).presheaf.map (homOfLE h).op
        (pullbackSections f L U (r • s))) = _
  rw [pullbackSections_smul, res_smul, Scheme.Modules.Hom.app_smul]
  rfl

private theorem comparisonLocalSection_global
    {X Y : Scheme.{u}} (f : X ⟶ Y) {L : Y.Modules} {M : X.Modules}
    (e : (Scheme.Modules.pullback f).obj L ≅ M)
    {U : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U) (s : Γ(L, ⊤)) :
    comparisonLocalSection f e h (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) =
      M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (e.hom.app ⊤ (pullbackLocalSection f s)) := by
  change e.hom.app V
      (((Scheme.Modules.pullback f).obj L).presheaf.map (homOfLE h).op
        (pullbackSections f L U (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s))) = _
  rw [pullbackSections_map, res_res]
  exact Scheme.Modules.Hom.app_presheaf_map e.hom (homOfLE (le_top : V ≤
    ⊤)) (pullbackLocalSection f s)

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ)

local notation "𝒜R" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "𝒜A" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A

/-- The actual twisting-power comparison sends the original pulled
coordinate section power to the corresponding original coordinate power. -/
theorem twistingPowerBaseChangeIso_hom_coordinatePower (d : ℕ) (i : Fin (n + 1)) :
    (twistingPowerBaseChangeIso R A n d).hom.app ⊤
        (pullbackLocalSection (map R A n)
          (tensorPowSection (twistingCoordinateSection R n i) d)) =
      tensorPowSection (twistingCoordinateSection A n i) d := by
  let e : (Scheme.Modules.pullback (map R A n)).obj (twistingSheaf R n) ≅
      twistingSheaf A n := twistingSheafBaseChangeIso R A n
  have hpb := pullbackTensorPowIso_hom_app_pullbackLocalSection (map R A n)
    (twistingSheaf R n) (twistingCoordinateSection R n i) d
  have hpow := tensorPowMapIso_hom_app_tensorPowSection e
    (pullbackLocalSection (map R A n) (twistingCoordinateSection R n i)) d
  have hbase : e.hom.app ⊤
      (pullbackLocalSection (map R A n) (twistingCoordinateSection R n i)) =
        twistingCoordinateSection A n i := twistingSheafBaseChangeIso_hom_coordinate R A n i
  exact (congrArg ((tensorPowMapIso e d).hom.app ⊤) hpb).trans
    (hpow.trans (congrArg (fun s : Γ(twistingSheaf A n, ⊤) => tensorPowSection s d) hbase))

/-- Original polynomial sections commute with actual coefficient
base change under the constructed twisting-power isomorphism. -/
theorem polynomialTwistingSection_baseChange (d : ℕ) (p : 𝒜R d) :
    (twistingPowerBaseChangeIso R A n d).hom.app ⊤
        (pullbackLocalSection (map R A n) (polynomialTwistingSection R n d p)) =
      polynomialTwistingSection A n d ((coeffGradedHom R n (algebraMap R A)).gradedAddHom d p) := by
  let L : (Proj 𝒜R).Modules := (twistingSheaf R n).tensorPow d
  let M : (Proj 𝒜A).Modules := (twistingSheaf A n).tensorPow d
  let e : (Scheme.Modules.pullback (map R A n)).obj L ≅ M :=
    twistingPowerBaseChangeIso R A n d
  apply (eq_of_forall_map_homOfLE_eq_and_exists_of_compatible M (twistingCover A n) ⊤
    (fun _ => le_top) (iSup_twistingCover A n).ge).1
  intro j
  let i : Fin (n + 1) := j.down
  let U : (Proj 𝒜R).Opens := standardOpen R n i
  let V : (Proj 𝒜A).Opens := standardOpen A n i
  have h : V ≤ map R A n ⁻¹ᵁ U := (map_preimage_basicOpen_X R A n i).ge
  let s : Γ(L, ⊤) := polynomialTwistingSection R n d p
  let t : Γ(L, ⊤) := tensorPowSection (twistingCoordinateSection R n i) d
  let t' : Γ(M, ⊤) := tensorPowSection (twistingCoordinateSection A n i) d
  have hs : L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s =
      homogeneousRatioSection R n d p i • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t :=
    polynomialTwistingSection_restrict R n d p i
  have hc : (map R A n).appLE U V h (homogeneousRatioSection R n d p i) =
      homogeneousRatioSection A n d ((coeffGradedHom R n (algebraMap R A)).gradedAddHom d p) i :=
    homogeneousRatioSection_baseChange R A n d p i
  have ht : comparisonLocalSection (map R A n) e h
      (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t) =
      M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t' :=
    (comparisonLocalSection_global (map R A n) e h t).trans
      (congrArg (fun x : Γ(M, ⊤) => M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op x)
        (twistingPowerBaseChangeIso_hom_coordinatePower R A n d i))
  refine (comparisonLocalSection_global (map R A n) e h s).symm.trans ?_
  refine (congrArg (comparisonLocalSection (map R A n) e h) hs).trans ?_
  refine (comparisonLocalSection_smul (map R A n) e h (homogeneousRatioSection R n d p i)
    (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t)).trans ?_
  exact (congrArg₂ (fun (r : Γ(Proj 𝒜A, V)) (x : Γ(M, V)) => r • x) hc ht).trans
    (polynomialTwistingSection_restrict A n d ((coeffGradedHom R n
      (algebraMap R A)).gradedAddHom d p) i).symm

end AlgebraicGeometry.ProjSpace
