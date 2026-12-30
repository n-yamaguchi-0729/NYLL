/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.AmpleSection
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed

/-!
# Affine complements of ample sections

Use the canonical nonvanishing locus of a global section. Its affineness
follows from universal closedness over an affine base. The comparison with
the zero scheme is set-theoretic and also applies to a nonregular section.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

open scoped Scheme.Modules

/-- The complement of the zero scheme of an ample section is an affine
open. Both immersions are into the original scheme. -/
theorem exists_affineOpen_complement_zeroScheme {X S : Scheme.{u}} [IsAffine S]
    (p : X ⟶ S) [UniversallyClosed p] (L : X.Modules)
    [h : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Scheme.Modules.IsAmple X L) (s : Γ(L, ⊤)) :
    ∃ U : X.Opens, IsAffineOpen U ∧
      Set.range U.ι.base = (Set.range (zeroScheme X L s).subschemeι.base)ᶜ := by
  let : Stacks.Ample.IsInvertibleModule X L := h
  have ha := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr hL
  have hc := Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ p
  refine ⟨Stacks.NonvanishingOpen.nonvanishingOpen X L s,
    Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple L ha hc s,
    ?_⟩
  rw [Scheme.Opens.range_ι, Scheme.IdealSheafData.range_subschemeι]
  exact Set.ext (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L s)

end AlgebraicGeometry
