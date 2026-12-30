/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Embedding

/-!
# Successive ultrapowers of fields

A two-stage family has one ultrafilter on the pairs of indices. Sending
a germ of this family to its iterated germ respects the ground field,
so Hilbert points can be tested in the iterated extension.
-/

@[expose] public section

namespace HilbertianFields

open Filter

variable {I J K : Type*} [Field K]

/-- The product ultrafilter representing an outer and then an inner
eventual quantifier. -/
def iteratedFilter (D : Ultrafilter I) (E : Ultrafilter J) : Ultrafilter (I × J) :=
  D.bind fun i => E.map (Prod.mk i)

/-- The order of quantifiers for the product ultrafilter. -/
theorem eventually_iteratedFilter (D : Ultrafilter I) (E : Ultrafilter J) {p : I × J → Prop} :
    (∀ᶠ a in (iteratedFilter D E).toFilter, p a) ↔
    ∀ᶠ i in D.toFilter, ∀ᶠ j in E.toFilter, p (i, j) := Iff.rfl

/-- Evaluate a germ in two stages. -/
noncomputable def iteratedGerm (D : Ultrafilter I) (E : Ultrafilter J) :
    Germ (iteratedFilter D E).toFilter K →ₐ[K] Germ D.toFilter (Germ E.toFilter K) where
  toFun a := a.liftOn (fun f => Germ.coeRingHom D.toFilter fun i =>
    Germ.coeRingHom E.toFilter fun j => f (i, j)) (by
      intro f g h
      exact Germ.coe_eq.mpr (((eventually_iteratedFilter D E).mp h).mono
        fun _ hi => Germ.coe_eq.mpr hi))
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by induction x, y using Germ.inductionOn₂; rfl
  map_mul' x y := by induction x, y using Germ.inductionOn₂; rfl
  commutes' _ := rfl

end HilbertianFields
