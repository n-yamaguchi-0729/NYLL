/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.CategoryTheory.OverPullbackLeft

/-! # Comparison formulas for the Picard base-change functor -/

public section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C T T' : Scheme.{u}} (c : C ⟶ Spec (.of R))
  {t : T ⟶ Spec (.of R)} {t' : T' ⟶ Spec (.of R)}

theorem baseChangeFunctor_map_postComp {X X' : Scheme.{u}}
    {x : X ⟶ Spec (.of R)} {x' : X' ⟶ Spec (.of R)} (φ : SchemeHomOver x x')
    (ψ : SchemeHomOver t' x) :
    (baseChangeFunctor c).map (schemeHomOverToOverHom ψ) ≫
      (baseChangeFunctor c).map (schemeHomOverToOverHom φ) =
      (baseChangeFunctor c).map (schemeHomOverToOverHom (postComp φ ψ)) :=
  baseChangeSnd_comp c φ ψ

theorem rigSection_baseChangeFunctor (ε : SchemeHomOver (𝟙 (Spec (.of R))) c)
    (s : SchemeHomOver t' t) :
    rigSection c t' ε ≫ (baseChangeFunctor c).map (schemeHomOverToOverHom s) =
      s.val ≫ rigSection c t ε :=
  rigSection_baseChangeSnd c ε s

end AlgebraicGeometry.RelPicard
