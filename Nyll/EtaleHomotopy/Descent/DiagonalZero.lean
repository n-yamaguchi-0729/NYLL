/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.DiagonalExact

/-!
# The degree-zero comparison for diagonals

The décalage argument in degree zero needs only the zeroth homology
of the zeroth row of the kernel. No vanishing in higher degrees of
the source is required.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

universe v u

namespace EtaleHomotopy.Bisimplicial

open SimplicialObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y : SimplicialObject (SimplicialObject C)}

/-- Zeroth homology of the diagonal vanishes if it vanishes on the zeroth row. -/
theorem diag_exactAt_zero (X : SimplicialObject (SimplicialObject C))
    (h : ((alternatingFaceMapComplex C).obj (X _⦋0⦌)).ExactAt 0) :
    ((alternatingFaceMapComplex C).obj ((diag C).obj X)).ExactAt 0 := by
  have hd := (quasiIsoAt_iff_exactAt' (decEquiv X).hom 0 h).mp inferInstance
  exact (exact_diagChains (decSequence_shortExact X)).exactAt_X₃ 0
    (hd.isZero_homology.epi _) (fun j hj ↦ (Nat.succ_ne_zero j hj).elim)

/-- A degree-zero isomorphism and a degree-one surjection on the zeroth
row of an epimorphism suffice for a degree-zero isomorphism on the diagonal. -/
theorem quasiIsoAt_zero_diag_of_epi (f : X ⟶ Y) [Epi f]
    (h₀ : QuasiIsoAt ((alternatingFaceMapComplex C).map (f.app (op ⦋0⦌))) 0)
    (h₁ : Epi (HomologicalComplex.homologyMap
      ((alternatingFaceMapComplex C).map (f.app (op ⦋0⦌))) 1)) :
    QuasiIsoAt ((alternatingFaceMapComplex C).map ((diag C).map f)) 0 := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have h : S.ShortExact := ShortComplex.ShortExact.mk'
    (S.exact_of_f_is_kernel (kernelIsKernel f)) (inferInstanceAs (Mono (kernel.ι f)))
    (inferInstanceAs (Epi f))
  have k := exact_chains (h.map_of_exact ((evaluation _ (SimplicialObject C)).obj (op ⦋0⦌)))
  have hd := diag_exactAt_zero (kernel f) (k.exactAt_X₁ 0
    (IsIso.mono_of_iso (HomologicalComplex.homologyMap
      ((alternatingFaceMapComplex C).map (f.app (op ⦋0⦌))) 0)) (by
        intro i hi
        change 0 + 1 = i at hi
        subst i
        exact h₁))
  let T := (S.map (diag C)).map (alternatingFaceMapComplex C)
  have e := exact_diagChains h
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (HomologicalComplex.homologyMap T.g 0)
  have : Mono (HomologicalComplex.homologyMap T.g 0) :=
    (e.homology_exact₂ 0).mono_g (hd.isZero_homology.eq_of_src _ _)
  have := e.epi_g
  have := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel T.g 0
    (fun j h ↦ Nat.succ_ne_zero j h)
  exact isIso_of_mono_of_epi _

end EtaleHomotopy.Bisimplicial
