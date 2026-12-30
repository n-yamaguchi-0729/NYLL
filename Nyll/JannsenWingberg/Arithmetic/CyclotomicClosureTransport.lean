/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Kummer.Concrete.GaloisClosureTransport
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Group.Subgroup.Map

/-! # The same finite cyclotomic action under a field-closure comparison -/

public section

namespace JannsenWingberg.CyclotomicMarking

variable {K L M : Type*} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M]

/-- Conjugation by the supplied field equivalence preserves the finite
exponent on the same transported primitive root. -/
theorem autToPow_closureTransport (t : L ≃ₐ[K] M) {n : ℕ} [NeZero n]
    {ζ : L} {η : M} (hζ : IsPrimitiveRoot ζ n) (hη : IsPrimitiveRoot η n)
    (hRoot : t ζ = η) (g : Gal(L/K)) :
    hη.autToPow K (KummerTheory.galoisClosureTransport t g) = hζ.autToPow K g := by
  apply Units.ext
  apply ZMod.val_injective
  apply hη.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  calc
    η ^ (hη.autToPow K (KummerTheory.galoisClosureTransport t g) : ZMod n).val =
        KummerTheory.galoisClosureTransport t g η := hη.autToPow_spec K _
    _ = t (g ζ) := by
      rw [← hRoot, KummerTheory.galoisClosureTransport_apply, t.symm_apply_apply]
    _ = t (ζ ^ (hζ.autToPow K g : ZMod n).val) :=
      congrArg t (hζ.autToPow_spec K g).symm
    _ = η ^ (hζ.autToPow K g : ZMod n).val := by rw [map_pow, hRoot]

/-- The subgroup image of the finite character is unchanged by the same
field and actual Galois-group transport. -/
theorem map_autToPow_closureTransport (t : L ≃ₐ[K] M) {n : ℕ} [NeZero n]
    (P : Subgroup Gal(L/K)) {ζ : L} {η : M}
    (hζ : IsPrimitiveRoot ζ n) (hη : IsPrimitiveRoot η n) (hRoot : t ζ = η) :
    (P.map (KummerTheory.galoisClosureTransport t).toMulEquiv.toMonoidHom).map
        (hη.autToPow K) = P.map (hζ.autToPow K) := by
  have hHom : (hη.autToPow K).comp
      (KummerTheory.galoisClosureTransport t).toMulEquiv.toMonoidHom = hζ.autToPow K := by
    apply MonoidHom.ext
    intro g
    exact autToPow_closureTransport t hζ hη hRoot g
  exact (Subgroup.map_map P (hη.autToPow K)
    (KummerTheory.galoisClosureTransport t).toMulEquiv.toMonoidHom).trans
      (congrArg (fun f : Gal(L/K) →* (ZMod n)ˣ => P.map f) hHom)

end JannsenWingberg.CyclotomicMarking
