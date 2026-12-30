/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.SchemeTheory.Gluing.RecoveredPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.UniversalHomeomorphism
public import Nyll.SchemeTheory.FiniteEtale.Geometry

/-! # Descent of locally finite étale objects along universal homeomorphisms -/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Cover

universe u

namespace EtaleFundamentalGroups

variable {X Y : Scheme.{u}} (ψ : Y ⟶ X) (𝒰 : X.OpenCover)
variable (M : ∀ i : 𝒰.I₀, Over (𝒰.X i))
variable (Z : Over Y)
variable (e : ∀ i : 𝒰.I₀,
  (Over.pullback (pullback.fst (𝒰.f i) ψ)).obj (M i) ≅
    (Over.pullback (pullback.snd (𝒰.f i) ψ)).obj Z)

variable [hM : ∀ i : 𝒰.I₀, IsFiniteEtale (M i).hom]

variable [IsIntegralHom ψ] [UniversallyInjective ψ] [Surjective ψ]

include hM e in
/-- Check finite étaleness on the pulled-back charts, then descend the whole
object by the equivalence of Tag 0BQN. -/
theorem exists_finiteEtale_model_of_local_models :
    ∃ N : FiniteEtale X,
      Nonempty ((Over.pullback ψ).obj ((FiniteEtale.forget X).obj N) ≅ Z) := by
  have hLocal : IsZariskiLocalAtTarget (@IsFiniteEtale : MorphismProperty Scheme.{u}) :=
    ((HasAffineProperty.iff
      (P := (@IsFiniteEtale : MorphismProperty Scheme.{u}))
      (Q := affineAnd RingHom.FiniteEtale)).mp inferInstance).1
  let : MorphismProperty.RespectsIso (@IsFiniteEtale : MorphismProperty Scheme.{u}) :=
    hLocal.toRespects
  have : IsFiniteEtale Z.hom := by
    apply IsZariskiLocalAtTarget.of_openCover (P := @IsFiniteEtale) (swappedPullbackCover ψ 𝒰)
    intro i
    let j : 𝒰.I₀ := i
    change IsFiniteEtale ((Over.pullback (pullback.snd (𝒰.f j) ψ)).obj Z).hom
    apply (MorphismProperty.cancel_left_of_respectsIso
      (@IsFiniteEtale : MorphismProperty Scheme.{u}) (e j).hom.left _).mp
    rw [Over.w (e j).hom]
    change IsFiniteEtale (pullback.snd (M j).hom (pullback.fst (𝒰.f j) ψ))
    infer_instance
  let F := FiniteEtale.pullback ψ
  have : F.IsEquivalence := FiniteEtale.pullback_isEquivalence_of_universalHomeomorphism ψ
  let V := FiniteEtale.mk Z.hom
  exact ⟨F.objPreimage V, ⟨(FiniteEtale.forget Y).mapIso (F.objObjPreimageIso V)⟩⟩

end EtaleFundamentalGroups
