/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementReindex
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Vanishing by refinement

If a cochain becomes zero after refinement, so does its cohomology
class. In particular, a coefficient map along which every cochain can
locally be lifted has cokernel with zero cohomology in every degree.
No compatible choices of lifts in neighboring degrees are needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace EtaleHomotopy.RefinementComplex

open HomologicalComplex

private theorem homologyMap_apply_eq_zero {C D : CochainComplex Ab.{u} ℕ}
    (φ : C ⟶ D) (n : ℕ) (x : C.cycles n) (h : φ.f n (C.iCycles n x) = 0) :
    homologyMap φ n (C.homologyπ n x) = 0 := by
  have hx : cyclesMap φ n x = 0 := by
    apply (AddCommGrpCat.mono_iff_injective (D.iCycles n)).mp inferInstance
    rw [map_zero, ← ConcreteCategory.comp_apply, cyclesMap_i, ConcreteCategory.comp_apply, h]
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply, hx,
    map_zero]

variable {I : Type u} [SmallCategory I] {r : HomRel I}
  {A : Type*} [Category* A] [Abelian A] (K : RefinementComplex r A Ab.{u})

variable {J : Type u} [SmallCategory J] (a : J ⥤ CategoryTheory.Quotient r)

/-- If every cochain dies after a refinement within the chosen diagram,
the cohomology colimit over that diagram vanishes. -/
theorem isZero_of_exists_refinement (F : A) (n : ℕ)
    (h : ∀ (i : J) (x : ((K.functor.obj F).obj (op (a.obj i).as)).X n),
      ∃ (j : J) (g : j ⟶ i) (f : (a.obj j).as ⟶ (a.obj i).as),
        a.map g = (CategoryTheory.Quotient.functor r).map f ∧
        ((K.functor.obj F).map f.op).f n x = 0) :
    IsZero (colimit (a.op ⋙ K.cohomology n F)) := by
  let H := a.op ⋙ K.cohomology n F
  apply (IsZero.iff_id_eq_zero _).mpr
  apply colimit.hom_ext (F := H)
  intro U
  rw [Category.comp_id, comp_zero]
  let C := (K.functor.obj F).obj (op (a.obj U.unop).as)
  apply (cancel_epi (C.homologyπ n)).mp
  erw [comp_zero]
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨j, g, f, hg, hf⟩ := h U.unop (C.iCycles n x)
  have hw : H.map g.op ≫ colimit.ι H (op j) = colimit.ι H U := colimit.w H g.op
  have hx : H.map g.op (C.homologyπ n x) = 0 := by
    change (K.cohomology n F).map (a.map g).op (C.homologyπ n x) = 0
    erw [hg]
    exact homologyMap_apply_eq_zero ((K.functor.obj F).map f.op) n x hf
  erw [← hw, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx, map_zero]
  rfl

variable {F G : A}

/-- Cochains with `G` coefficients lift to `F` after refinement. -/
def HasLifts (p : F ⟶ G) : Prop :=
  ∀ (n : ℕ) (i : I) (x : ((K.functor.obj G).obj (op i)).X n),
    ∃ (j : I) (f : j ⟶ i) (y : ((K.functor.obj F).obj (op j)).X n),
      ((K.functor.map p).app (op j)).f n y = ((K.functor.obj G).map f.op).f n x

/-- Cochains lift along a refinement chosen in the prescribed diagram.
The representative is part of the witness since cochains need not
already be invariant under homotopy. -/
def HasLiftsAlong (p : F ⟶ G) : Prop :=
  ∀ (n : ℕ) (i : J) (x : ((K.functor.obj G).obj (op (a.obj i).as)).X n),
    ∃ (j : J) (g : j ⟶ i) (f : (a.obj j).as ⟶ (a.obj i).as)
      (y : ((K.functor.obj F).obj (op (a.obj j).as)).X n),
      a.map g = (CategoryTheory.Quotient.functor r).map f ∧
      ((K.functor.map p).app (op (a.obj j).as)).f n y = ((K.functor.obj G).map f.op).f n x

/-- Cochain groups preserve epimorphisms of coefficients. -/
theorem epi_app_f (p : F ⟶ G) [Epi p] (i : I) (n : ℕ) :
    Epi (((K.functor.map p).app (op i)).f n) := by
  have hS : (ShortComplex.kernelSequence p).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p) inferInstance
      (show Epi p from inferInstance)
  exact ((K.exact hS (op i)).map_of_exact (eval _ _ n)).epi_g

variable {K a} {p : F ⟶ G}

/-- Ordinary lifting supplies a representative in the full quotient diagram. -/
theorem HasLifts.along_id (h : K.HasLifts p) :
    K.HasLiftsAlong (𝟭 (CategoryTheory.Quotient r)) p := by
  intro n U x
  obtain ⟨V, f, y, hy⟩ := h n U.as x
  exact ⟨(CategoryTheory.Quotient.functor r).obj V,
    (CategoryTheory.Quotient.functor r).map f, f, y, rfl, hy⟩

/-- A cochain with coefficients in the cokernel of a locally liftable
map becomes zero on some refinement. -/
theorem HasLiftsAlong.cokernel_zero (h : K.HasLiftsAlong a p) (n : ℕ) (i : J)
    (x : ((K.functor.obj (cokernel p)).obj (op (a.obj i).as)).X n) :
    ∃ (j : J) (g : j ⟶ i) (f : (a.obj j).as ⟶ (a.obj i).as),
      a.map g = (CategoryTheory.Quotient.functor r).map f ∧
      ((K.functor.obj (cokernel p)).map f.op).f n x = 0 := by
  let q := cokernel.π p
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (K.epi_app_f q (a.obj i).as n) x
  obtain ⟨j, g, f, y, hg, hy⟩ := h n i z
  refine ⟨j, g, f, hg, ?_⟩
  have hn := HomologicalComplex.congr_hom ((K.functor.map q).naturality f.op) n
  have hz := HomologicalComplex.congr_hom
    (NatTrans.congr_app ((K.functor.map_comp p q).symm.trans
      ((congrArg K.functor.map (cokernel.condition p)).trans (K.functor.map_zero _ _)))
      (op (a.obj j).as)) n
  change ((K.functor.map p).app _).f n ≫ ((K.functor.map q).app _).f n = 0 at hz
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at hn
  rw [← ConcreteCategory.comp_apply, ← hn,
    ConcreteCategory.comp_apply, ← hy, ← ConcreteCategory.comp_apply, hz]
  rfl

/-- A locally liftable map has acyclic cokernel in the selected diagram. -/
theorem HasLiftsAlong.isZero_cokernel [IsCofiltered J]
    (h : K.HasLiftsAlong a p) (n : ℕ) :
    IsZero ((K.reindexedDelta a).functor n |>.obj (cokernel p)) :=
  K.isZero_of_exists_refinement a _ _ (h.cokernel_zero n)

/-- A locally liftable map has acyclic cokernel after passage to the
colimit of hypercover cohomology. -/
theorem HasLifts.isZero_cokernel [IsCofiltered (CategoryTheory.Quotient r)]
    (h : K.HasLifts p) (n : ℕ) :
    IsZero ((K.colimitDelta.functor n).obj (cokernel p)) :=
  h.along_id.isZero_cokernel n

end EtaleHomotopy.RefinementComplex
