/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.FiniteEtale.Forget.FiniteCoproducts
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.ForgetfulFunctors

/-!
# Finite colimits of finite étale covers and underlying schemes

The comparison with `FiniteEtaleOver` transports the two forgetful-functor
results of Stacks Project Tag 0BNA to the category of finite étale covers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.FiniteEtale

variable (X : Scheme.{u})

/-- The forgetful functor to schemes over the base preserves finite colimits. -/
instance forgetPreservesFiniteColimits : PreservesFiniteColimits (forget X) := by
  let : PreservesFiniteColimits (finiteEtaleOverForgetOver X) :=
    preservesFiniteColimits_finiteEtaleOverForgetOver X
  change PreservesFiniteColimits ((equivStacks X).functor ⋙ finiteEtaleOverForgetOver X)
  exact comp_preservesFiniteColimits _ _

/-- The forgetful functor to the underlying schemes preserves finite colimits. -/
instance forgetCompOverForgetPreservesFiniteColimits :
    PreservesFiniteColimits (forget X ⋙ Over.forget X) := by
  let : PreservesFiniteColimits (finiteEtaleOverForget X) :=
    preservesFiniteColimits_finiteEtaleOverForget X
  change PreservesFiniteColimits ((equivStacks X).functor ⋙ finiteEtaleOverForget X)
  exact comp_preservesFiniteColimits _ _

/-- The forgetful functor to schemes over the base preserves coequalizers. -/
instance forgetPreservesCoequalizers :
    PreservesColimitsOfShape WalkingParallelPair (forget X) :=
  preservesColimitsOfShapeOfPreservesFiniteColimits (forget X) WalkingParallelPair

/-- The forgetful functor to the underlying schemes preserves coequalizers. -/
instance forgetCompOverForgetPreservesCoequalizers :
    PreservesColimitsOfShape WalkingParallelPair (forget X ⋙ Over.forget X) :=
  preservesColimitsOfShapeOfPreservesFiniteColimits (forget X ⋙ Over.forget X) WalkingParallelPair

end AlgebraicGeometry.FiniteEtale
