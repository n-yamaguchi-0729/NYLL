/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Kummer.MixedCharacteristicPrimeDetection
public import Nyll.GaloisCohomology.Kummer.ModPrimeCohomologyDetection

/-! # Prime-degree cohomology detection without a roots-of-unity hypothesis

A prime-degree Galois extension of a mixed-characteristic discretely valued
field acts nontrivially on mod-`p` first cohomology. The base field may be
incomplete and need not contain the `p`th roots of unity.
-/

@[expose] public section

namespace AbFaithfulness
open KummerTheory ValuationTheory.DiscreteValuationField
universe u v

theorem prime_degree_cohomology_of_mixedChar
    {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [CharZero K] (base : DVF.{u, v} K)
    (p r : ℕ) [Fact p.Prime] [Fact r.Prime] [CharP base.residueField p]
    (hdegree : Module.finrank K L = r) :
    ∃ τ : Gal(L/K), relativeGaloisH1Action (n := p) K L τ ≠ 1 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨τ, _, z, hz⟩ := prime_order_detection_of_mixedChar base p r hdegree
  exact ⟨τ⁻¹, inverse_relativeH1Action_ne_one_of_moved_abelianModPower K L p τ z hz⟩

end AbFaithfulness
