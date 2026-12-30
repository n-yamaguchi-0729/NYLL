/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.GenericRestriction
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.GermClosure
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.GermPermutations
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.RootComparison

/-!
# Transferring a generic Galois group to a family of polynomials

Transport the generic roots into an ultrapower of a separably closed
normal extension, then choose representatives of this finite tuple.
The absence of extra separable invariants implies that the families
of automorphisms induce all generic Galois permutations. Hence almost
every tuple of representatives realizes the same Galois action.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {I F K Ω : Type*} [Field F] [Field K] [Field Ω] [Algebra K Ω]
  {D : Ultrafilter I} [Algebra F (Germ D.toFilter Ω)]

private theorem roots_representatives {p : F[X]}
    [Fact (p.map (algebraMap F (Germ D.toFilter Ω))).Splits] :
    ∃ r : I → p.rootSet p.SplittingField → Ω,
      ∀ x, germTuple D r x = (Polynomial.Gal.rootsEquivRootsAux p (Germ D.toFilter Ω) x).val := by
  let e := Polynomial.Gal.rootsEquivRootsAux p (Germ D.toFilter Ω)
  have hex (x : p.rootSet p.SplittingField) :
      ∃ f : I → Ω, Germ.coeRingHom D.toFilter f = (e x).val := by
    induction (e x).val using Germ.inductionOn with
    | _ f => exact ⟨f, rfl⟩
  choose f hf using hex
  exact ⟨fun i x ↦ f x i, hf⟩

/-- Transfer of Galois actions to a family of specializations. The
hypotheses record evaluation in the ultrapower and the separable
invariants of the action of families of automorphisms. -/
theorem eventually_sameGaloisAction_of_germ [Normal K Ω] [IsSepClosed Ω]
    {p : F[X]} (hp : p.Separable) (q : I → K[X])
    (hd : ∀ᶠ i in D.toFilter, q i ≠ 0 ∧ (q i).natDegree ≤ p.natDegree)
    (hev : ∀ z : I → Ω, aeval (Germ.coeRingHom D.toFilter z) p =
      Germ.coeRingHom D.toFilter (fun i ↦ aeval (z i) (q i)))
    (ρ : (I → Gal(Ω/K)) →* Gal(Germ D.toFilter Ω/F))
    (hc : ∀ σ b, ρ σ b = germAction D σ b)
    (hρ : ∀ b : Germ D.toFilter Ω, IsSeparable F b → (∀ σ, ρ σ b = b) →
      b ∈ Set.range (algebraMap F (Germ D.toFilter Ω))) :
    ∀ᶠ i in D.toFilter,
      (q i).natDegree = p.natDegree ∧ (q i).Separable ∧ SameGaloisAction p (q i) := by
  let U := Germ D.toFilter Ω
  have : IsSepClosed U := isSepClosed_germ D
  have : Fact (p.map (algebraMap F U)).Splits := ⟨IsSepClosed.splits_codomain p hp⟩
  let e := Polynomial.Gal.rootsEquivRootsAux p U
  let τ := (Polynomial.Gal.restrict p U).comp ρ
  have hτ : Function.Surjective τ := surjective_gal_restrict_comp_of_fixed hp ρ hρ
  obtain ⟨r, hr⟩ := roots_representatives (p := p) (Ω := Ω) (D := D)
  have hi : Function.Injective (germTuple D r) := by
    intro x y h
    exact e.injective (Subtype.ext ((hr x).symm.trans (h.trans (hr y))))
  have ha (σ : I → Gal(Ω/K)) (x : p.rootSet p.SplittingField) :
      germAction D σ (germTuple D r x) = germTuple D r (τ σ • x) := by
    rw [← hc, hr, hr]
    exact ((ρ σ).restrictNormal_commutes p.SplittingField x.val).symm
  have hev' : ∀ᶠ i in D.toFilter, ∀ x, aeval (r i x) (q i) = 0 := by
    apply eventually_all.mpr
    intro x
    have hz : aeval (germTuple D r x) p = 0 := by
      rw [hr]
      exact (mem_rootSet.mp (e x).property).2
    exact Germ.coe_eq.mp ((hev (fun i ↦ r i x)).symm.trans hz)
  filter_upwards [hd, eventually_injective_of_injective_germTuple r hi, hev',
    eventually_germ_permutations r τ hτ ha] with i hdi hii hri hpi
  exact sameGaloisAction_of_representatives hp hdi.1 hdi.2 (r i) hii hri hpi.1 hpi.2

end HilbertianFields
