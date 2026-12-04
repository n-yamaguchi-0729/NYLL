/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ArtinSchreierConstantKernel

/-!
# The original constant-coefficient Artin--Schreier exact sequence

The constructed kernel comparison gives the actual short exact sequence 0 -> constant Z/p ->
O_et -> O_et -> 0 on every scheme over F_p. Its original Ext boundary class vanishes
precisely when the original section is an Artin--Schreier difference, and restriction uses
the actual section-ring pullback. No cohomology vanishing is an input or a conclusion.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace EtaleCohomology

variable (p : ℕ) [Fact p.Prime] {X : Scheme}

/-- The native Artin--Schreier sequence with the original constant Z/p sheaf. -/
def constantPrimeArtinSchreierComplex (c : X ⟶ Spec (.of (ZMod p))) :
    ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat) :=
  ShortComplex.mk (constantPrimeToAdditive p c)
    (etaleArtinSchreier X p (artinSchreier_baseChar p c))
    (constantPrimeToAdditive_artinSchreier p c)

/-- The constant sequence is identified with the actual kernel sequence,
through the identity on both original additive sheaves. -/
def constantPrimeArtinSchreierComplexIso (c : X ⟶ Spec (.of (ZMod p))) :
    constantPrimeArtinSchreierComplex p c ≅
      etaleArtinSchreierComplex X p (artinSchreier_baseChar p c) :=
  ShortComplex.isoMk (constantPrimeArtinSchreierKernelIso p c) (Iso.refl _) (Iso.refl _)
    (by
      change constantPrimeToArtinSchreierKernel p c ≫
        kernel.ι (etaleArtinSchreier X p (artinSchreier_baseChar p c)) =
          constantPrimeToAdditive p c ≫ 𝟙 _
      rw [Category.comp_id]
      exact kernel.lift_ι _ _ _)
    (by
      change 𝟙 _ ≫ etaleArtinSchreier X p (artinSchreier_baseChar p c) =
        etaleArtinSchreier X p (artinSchreier_baseChar p c) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])

/-- The actual constant-coefficient Artin--Schreier sequence is short exact. -/
theorem constantPrimeArtinSchreierComplex_shortExact (c : X ⟶ Spec (.of (ZMod p))) :
    (constantPrimeArtinSchreierComplex p c).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso (constantPrimeArtinSchreierComplexIso p c)).mpr
    (etaleArtinSchreierComplex_shortExact X p (artinSchreier_baseChar p c))

/-- The original cohomology class of a section in the actual constant Z/p sheaf. -/
def constantPrimeArtinSchreierBoundary (c : X ⟶ Spec (.of (ZMod p))) (V : X.Etale)
    (a : Γ(V.left, ⊤)) :
    Sheaf.H'.{0} ((constantSheaf X.smallEtaleTopology AddCommGrpCat).obj
      (AddCommGrpCat.of (ZMod p))) 1 V :=
  cohomologyPresheafSectionBoundary X (constantPrimeArtinSchreierComplex p c)
    (constantPrimeArtinSchreierComplex_shortExact p c) V a

/-- The actual class vanishes exactly when its original equation has a section root. -/
theorem constantPrimeArtinSchreierBoundary_eq_zero_iff
    (c : X ⟶ Spec (.of (ZMod p))) (V : X.Etale) (a : Γ(V.left, ⊤)) :
    constantPrimeArtinSchreierBoundary p c V a = 0 ↔
      ∃ b : Γ(V.left, ⊤), b ^ p - b = a :=
  cohomologyPresheafSectionBoundary_eq_zero_iff X (constantPrimeArtinSchreierComplex p c)
    (constantPrimeArtinSchreierComplex_shortExact p c) V a

/-- Restriction is the original ring pullback on coefficients. -/
theorem constantPrimeArtinSchreierBoundary_restrict
    (c : X ⟶ Spec (.of (ZMod p))) {V W : X.Etale} (f : W ⟶ V) (a : Γ(V.left, ⊤)) :
    (((constantSheaf X.smallEtaleTopology AddCommGrpCat).obj
      (AddCommGrpCat.of (ZMod p))).cohomologyPresheaf 1).map f.op
        (constantPrimeArtinSchreierBoundary p c V a) =
      constantPrimeArtinSchreierBoundary p c W (f.left.appTop.hom a) :=
  cohomologyPresheafSectionBoundary_restrict X (constantPrimeArtinSchreierComplex p c)
    (constantPrimeArtinSchreierComplex_shortExact p c) f a

end EtaleCohomology
