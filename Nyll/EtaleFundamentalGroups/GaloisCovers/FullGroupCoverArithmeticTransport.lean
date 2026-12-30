/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FullGroupCoverTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr

/-!
# Marked mixed transport on arbitrary native Galois covers

A marked full fundamental-group isomorphism constructs every matching Galois
cover. Repointing it at its own function-field closure does not introduce an
arithmetic marking assumption over finite constants. The actual full cover
map then constructs the mixed map and its characteristic first map, with
original representatives and ambient deck labels retained.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Closed arithmetic kernels of compact groups are compact. -/
local instance fullCoverMarkedKernelCompact
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : P →ₜ* Γ) : CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

/-- Construct arbitrary matched Galois covers with marked mixed groups at
any target geometric point. All marking and first-map representative formulas
are derived from the original full isomorphism and actual covering maps. -/
theorem exists_galoisCover_markedMixedEquiv_at_any_point
    (k κ : Type u) [Field k] [Finite k] [Field κ]
    [Algebra k κ] [IsSepClosure k κ]
    {S T : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace T]
    (cS : S ⟶ Spec (.of k)) (cT : T ⟶ Spec (.of k))
    {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    (A : FiniteEtale S) [IsGalois A] (x : Spec (.of Ω) ⟶ A.left)
    (yi : Spec (.of Ω') ⟶ T) (e : π₁ᵉᵗ(x ≫ A.hom) ≃ₜ* π₁ᵉᵗ(yi))
    (he : ∀ g, arithmeticFundamentalGroupHom k κ cT yi (e g) =
      arithmeticFundamentalGroupHom k κ cS (x ≫ A.hom) g) (sigma : Set ℕ) :
    ∃ (B : FiniteEtale T) (_ : IsGalois B),
      ∀ (L : Type u) [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ B.left),
        let πA := arithmeticFundamentalGroupHom k κ (A.hom ≫ cS) x
        let πB := arithmeticFundamentalGroupHom k κ (B.hom ≫ cT) z
        ∃ (s : fiber (z ≫ B.hom) ≅ fiber yi) (r : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(z)),
          (∀ g, fundamentalGroupHom B.hom z (r g) =
            (e.trans (continuousConjAut s).symm) (fundamentalGroupHom A.hom x g)) ∧
          (∀ g, πB (r g) = πA g) ∧
          ∃ q : ArithmeticQuotient sigma πA.toMonoidHom.ker ≃ₜ*
              ArithmeticQuotient sigma πB.toMonoidHom.ker,
            (∀ g, q (arithmeticMk sigma πA.toMonoidHom.ker g) =
              arithmeticMk sigma πB.toMonoidHom.ker (r g)) ∧
            ∃ hq : ∀ w, arithmeticProjection sigma πB (q w) =
                arithmeticProjection sigma πA w,
              (∀ g, firstEquivOfMarked sigma πA πB q hq
                  (arithmeticFirstMk πA.toMonoidHom.ker g) =
                arithmeticFirstMk πB.toMonoidHom.ker (r g)) ∧
              ∃ θ : Aut A ≃* Aut B, ∀ σ : Aut A, ∃ g : π₁ᵉᵗ(x ≫ A.hom),
                (fiber (x ≫ A.hom)).map σ.asIso.hom (liftedFiberPoint A x) =
                  g • liftedFiberPoint A x ∧
                (fiber (z ≫ B.hom)).map (θ σ).asIso.hom (liftedFiberPoint B z) =
                  (e.trans (continuousConjAut s).symm) g • liftedFiberPoint B z := by
  obtain ⟨B, hB, hnative⟩ := exists_galoisCover_fullEquiv_at_any_point A x yi e
  let : IsGalois B := hB
  refine ⟨B, hB, ?_⟩
  intro L hL hsep z πA πB
  obtain ⟨s, r, hr, θ, hθ⟩ := hnative L z
  let b := continuousConjAut s
  have hb (g : π₁ᵉᵗ(z ≫ B.hom)) :
      arithmeticFundamentalGroupHom k κ cT yi (b g) =
        arithmeticFundamentalGroupHom k κ cT (z ≫ B.hom) g :=
    arithmeticFundamentalGroupHom_fiberIso_of_finite_base k κ cT (z ≫ B.hom) yi s g
  have hmark (g : π₁ᵉᵗ(x)) : πB (r g) = πA g := by
    calc
      πB (r g) = arithmeticFundamentalGroupHom k κ cT (z ≫ B.hom)
          (fundamentalGroupHom B.hom z (r g)) :=
        (arithmeticFundamentalGroupHom_comp k κ B.hom cT z (r g)).symm
      _ = arithmeticFundamentalGroupHom k κ cT yi
          (b (fundamentalGroupHom B.hom z (r g))) := (hb _).symm
      _ = arithmeticFundamentalGroupHom k κ cT yi
          (e (fundamentalGroupHom A.hom x g)) := by
        rw [hr]
        change arithmeticFundamentalGroupHom k κ cT yi
          (b (b.symm (e (fundamentalGroupHom A.hom x g)))) = _
        rw [b.apply_symm_apply]
      _ = arithmeticFundamentalGroupHom k κ cS (x ≫ A.hom)
          (fundamentalGroupHom A.hom x g) := he _
      _ = πA g := arithmeticFundamentalGroupHom_comp k κ A.hom cS x g
  have hker : πA.toMonoidHom.ker.map r.toMulEquiv.toMonoidHom = πB.toMonoidHom.ker := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (hmark g).trans hg
    · intro hy
      refine ⟨r.symm y, ?_, r.apply_symm_apply y⟩
      change πA (r.symm y) = 1
      rw [← hmark, r.apply_symm_apply]
      exact hy
  let q := arithmeticCongr sigma πA.toMonoidHom.ker πB.toMonoidHom.ker r hker
  have hq (w) : arithmeticProjection sigma πB (q w) = arithmeticProjection sigma πA w :=
    arithmeticCongr_over_base sigma πA πB r hker hmark w
  refine ⟨s, r, hr, hmark, q, (fun _ => rfl), hq, ?_, θ, hθ⟩
  intro g
  change firstEquivOfMarked sigma πA πB q hq
    (firstProjection _ sigma (arithmeticMk sigma _ g)) = _
  rw [firstEquivOfMarked_firstProjection]
  rfl

end AlgebraicGeometry.FiniteEtale
