/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.EtaleCochains
public import Nyll.EtaleHomotopy.Site.EtaleSpectralSequence
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.Zero

/-!
# Acyclicity from the rows of a simplicial scheme

If every restriction of an abelian sheaf is acyclic, and the alternating
complex of its sections on whole levels is exact in positive degrees,
the sheaf is acyclic. We use the exact couple of the spectral sequence
of Friedlander, Proposition 2.4.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- When only the bottom row of the page can be nonzero and that row
is exact in positive degrees, all the positive internal groups vanish. -/
theorem InitialCouple.isZero_of_exact_bottom (C : InitialCouple.{u})
    (h : ∀ p q, IsZero (C.E p (q + 1)))
    (hex : ∀ p (x : C.E (p + 1) 0), C.j (p + 2) 0 (C.k (p + 1) 0 x) = 0 →
      ∃ y, C.j (p + 1) 0 (C.k p 0 y) = x)
    (p q : ℕ) : IsZero (C.D p (q + 1)) := by
  apply AddCommGrpCat.isZero_iff_subsingleton.mpr
  suffices ∀ x : C.D p (q + 1), x = 0 from
    ⟨fun x y => (this x).trans (this y).symm⟩
  induction q generalizing p with
  | zero =>
    intro x
    have := AddCommGrpCat.subsingleton_of_isZero (h p 0)
    obtain ⟨y, rfl⟩ := (C.ij p 0 x).mp (Subsingleton.elim _ _)
    have hy := (C.jk (p + 1) 0).apply_apply_eq_zero y
    obtain ⟨z, hz⟩ := hex p (C.j (p + 1) 0 y) (by rw [hy, map_zero])
    rw [← C.j_zero _ hz]
    exact (C.ki p 0).apply_apply_eq_zero z
  | succ q ih =>
    intro x
    have := AddCommGrpCat.subsingleton_of_isZero (h p (q + 1))
    obtain ⟨y, rfl⟩ := (C.ij p (q + 1) x).mp (Subsingleton.elim _ _)
    rw [ih _ y, map_zero]

open SimplexResolution

variable {X : SimplicialObject Scheme.{u}} (F : AbelianSheaf X)

/-- The bottom row of the first page consists of sections on whole levels. -/
def etaleBottomEquiv (p : ℕ) :
    ((integerResolution X).extCouple F).E p 0 ≃ (wholeCochains F.obj).X p :=
  Ext.homEquiv₀.trans ((sheafHomEquiv X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) p F).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv)

/-- The section of a degree-zero Ext class defined by an actual morphism. -/
theorem etaleBottomEquiv_mk₀ (p : ℕ) (f : (integerResolution X).obj (p + 1) ⟶ F) :
    etaleBottomEquiv F p (Ext.mk₀ f) =
      AddCommGrpCat.uliftZMultiplesAddEquiv _
        (sheafHomEquiv X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) p F f) :=
  congrArg (fun g => AddCommGrpCat.uliftZMultiplesAddEquiv _
    (sheafHomEquiv X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) p F g))
      (Ext.homEquiv₀.{u + 1}.apply_symm_apply f)

/-- The zero class represents the zero section. -/
theorem etaleBottomEquiv_zero (p : ℕ) : etaleBottomEquiv F p 0 = 0 := by
  change etaleBottomEquiv F p (0 : Ext.{u + 1} ((integerResolution X).obj (p + 1)) F 0) = _
  erw [← Ext.mk₀_zero, etaleBottomEquiv_mk₀, sheafHomEquiv_zero, map_zero]

private theorem bottom_boundary (p : ℕ) (f : (integerResolution X).obj (p + 1) ⟶ F) :
    etaleBottomEquiv F (p + 1) (Ext.mk₀ ((integerResolution X).d (p + 1) ≫ f)) =
      (wholeCochains F.obj).d p (p + 1) (etaleBottomEquiv F p (Ext.mk₀ f)) := by
  refine (etaleBottomEquiv_mk₀ F (p + 1) _).trans ?_
  refine Eq.trans ?_ (congrArg ((wholeCochains F.obj).d p (p + 1))
    (etaleBottomEquiv_mk₀ F p f).symm)
  exact congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv _)
    (sheafHomEquiv_d X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) p F f)

/-- The differential along the bottom row is the alternating sum of the faces. -/
theorem etaleBottomEquiv_d (p : ℕ) (x : ((integerResolution X).extCouple F).E p 0) :
    etaleBottomEquiv F (p + 1) (((integerResolution X).extCouple F).j (p + 1) 0
      (((integerResolution X).extCouple F).k p 0 x)) =
        (wholeCochains F.obj).d p (p + 1) (etaleBottomEquiv F p x) := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective.{u + 1} ((integerResolution X).obj (p + 1)) F).2 x
  exact (congrArg (etaleBottomEquiv F (p + 1))
    (((integerResolution X).extCouple_d F p 0 (Ext.mk₀ f)).trans
      (Ext.mk₀_comp_mk₀ _ _))).trans (bottom_boundary F p f)

/-- Acyclicity criterion for abelian étale sheaves on simplicial schemes. -/
theorem cohomology_isZero_of_acyclic_rows
    (hrows : ∀ p q : ℕ, IsZero ((levelCohomology (X _⦋p⦌) (q + 1)).obj
      ((restrictSheaf X (op ⦋p⦌) Ab.{u + 1}).obj F)))
    (h : ∀ n, (wholeCochains F.obj).ExactAt (n + 1))
    (n : ℕ) : IsZero ((cohomology X (n + 1)).obj F) := by
  refine ((integerResolution X).extCouple F).isZero_of_exact_bottom
    (fun p q => IsZero.of_iso (hrows p q) (etaleFirstPage F p (q + 1))) ?_ 0 n
  intro p x hx
  have he := ((wholeCochains F.obj).exactAt_iff' p (p + 1) (p + 2)
    (CochainComplex.prev_nat_succ p) (CochainComplex.next ℕ _)).mp (h p)
  have he' := (ShortComplex.ab_exact_iff_function_exact _).mp he
  have hz : (wholeCochains F.obj).d (p + 1) (p + 2) (etaleBottomEquiv F (p + 1) x) = 0 := by
    rw [← etaleBottomEquiv_d, hx, etaleBottomEquiv_zero]
  obtain ⟨y, hy⟩ := (he' _).mp hz
  refine ⟨(etaleBottomEquiv F p).symm y, (etaleBottomEquiv F (p + 1)).injective ?_⟩
  rw [etaleBottomEquiv_d, Equiv.apply_symm_apply]
  exact hy

/-- In particular it suffices that all rows are injective and the
alternating section complex is exact in positive degrees. -/
theorem cohomology_isZero_of_injective_rows
    [∀ m, Injective ((restrictSheaf X m Ab.{u + 1}).obj F)]
    (h : ∀ n, (wholeCochains F.obj).ExactAt (n + 1))
    (n : ℕ) : IsZero ((cohomology X (n + 1)).obj F) := by
  apply cohomology_isZero_of_acyclic_rows F _ h n
  intro p q
  apply AddCommGrpCat.isZero_iff_subsingleton.mpr
  exact Ext.subsingleton_of_injective.{u + 1} _
    ((restrictSheaf X (op ⦋p⦌) Ab.{u + 1}).obj F) q

end EtaleHomotopy
