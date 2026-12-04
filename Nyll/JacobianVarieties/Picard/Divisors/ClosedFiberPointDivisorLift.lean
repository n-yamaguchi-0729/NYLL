/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SectionCompEqSmooth
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackOfPointLineBundleIsoIdealModuleIso
public import Nyll.JacobianVarieties.Picard.Deformation.TrivialModDeformationsMapH1TensorNatural
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group

/-! # Lifting signed point divisors to a Henselian family -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry NeronModelInfra

namespace AlgebraicGeometry.RelPicard

universe u

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
variable {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}

private def pointDivisorFactor [IsSeparated c] (p : Bool × SchemeHomOver t c) :
    (pullback c t).Modules :=
  if p.1 then (RelEffCartierDiv.ofPoint c p.2.1 p.2.2).lineBundle
  else (RelEffCartierDiv.ofPoint c p.2.1 p.2.2).idealModule

/-- A tensor product of point divisor bundles and their inverses. The sign
`true` denotes the line bundle of the effective point divisor. -/
def signedPointDivisorBundle [IsSeparated c]
    (d : List (Bool × SchemeHomOver t c)) : (pullback c t).Modules :=
  d.foldr (fun p M => pointDivisorFactor c p ⊗ M) (𝟙_ _)

open JacobianVarieties.Picard.Proofs.Exists_trivialModDeformations_map_H1_tensor_natural in
open P2mTJ2 RelEffCartierDiv in
/-- Lift the actual residue points by smoothness and pull back their positive and
negative divisor factors along the closed fibre. -/
theorem exists_lift_signedPointDivisorBundle
    [HenselianLocalRing R] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let ρ : SchemeHomOver s (𝟙 (Spec (.of R))) := ⟨s, Category.comp_id s⟩
    ∀ d : List (Bool × SchemeHomOver s c),
      ∃ Q : RigidifiedLineBundle c ε (𝟙 (Spec (.of R))),
        Nonempty ((Q.pullbackAlong ρ).L ≅ signedPointDivisorBundle c d) := by
  intro s ρ d
  let t₀ := 𝟙 (Spec (.of R))
  let r := baseChangeSnd c ρ
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  induction d with
  | nil =>
    exact ⟨.unit t₀, ⟨Scheme.Modules.pullbackUnitIso r⟩⟩
  | cons p d ih =>
    obtain ⟨Q, ⟨eQ⟩⟩ := ih
    obtain ⟨v, hv, hred⟩ := exists_section_comp_eq_of_smooth_of_henselianLocalRing c p.2.1 p.2.2
    let a : SchemeHomOver t₀ c := ⟨v, hv⟩
    let M := pointDivisorFactor c (p.1, a)
    have hM : Scheme.Modules.IsInvertible M := by
      let D := RelEffCartierDiv.ofPoint c v hv
      change Scheme.Modules.IsInvertible (if p.1 then D.lineBundle else D.idealModule)
      split
      · exact D.isInvertible_I.isInvertible_invModule
      · exact D.isInvertible_I.isInvertible_module
    let M' : RigidifiedLineBundle c ε t₀ :=
      ⟨M, hM, nonempty_iso_unit_of_isLocalRing (hM.pullback (rigSection c t₀ ε))⟩
    let U : C.Opens := ⊤
    let : SmoothOfRelativeDimension 1 (U.ι ≫ c) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (U.ι ≫ c))
    let b : SchemeHomOver s c := ⟨ρ.1 ≫ v, (Category.assoc _ _ _).trans
      ((congrArg (ρ.1 ≫ ·) hv).trans (Category.comp_id _))⟩
    have hb : b = p.2 := Subtype.ext hred
    have eM : Nonempty ((Scheme.Modules.pullback r).obj M ≅ pointDivisorFactor c (p.1, b)) := by
      obtain ⟨ePos, eNeg⟩ :=
        nonempty_pullback_ofPoint_lineBundle_iso_and_idealModule_iso_of_range_subset
          R c U a (fun _ _ => trivial) ρ b.2
      change Nonempty ((Scheme.Modules.pullback r).obj
        (if p.1 then (RelEffCartierDiv.ofPoint c v hv).lineBundle
          else (RelEffCartierDiv.ofPoint c v hv).idealModule) ≅
        (if p.1 then (RelEffCartierDiv.ofPoint c b.1 b.2).lineBundle
          else (RelEffCartierDiv.ofPoint c b.1 b.2).idealModule))
      by_cases hp : p.1 = true
      · simpa only [ite_eq_left hp] using ePos
      · simpa only [ite_eq_right hp] using eNeg
    rw [hb] at eM
    exact ⟨M'.tensor Q, ⟨(M'.nonempty_tensor_pullbackAlong_iso ρ Q).some ≪≫
      (eM.some ⊗ᵢ eQ)⟩⟩

end AlgebraicGeometry.RelPicard
