/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.InitialCouple
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# An exact couple concentrated along its bottom row

The edge map from the cycles in the bottom row is the first connecting
map followed by dimension shifting. Its kernel consists of the
boundaries. This gives a concrete comparison with the cohomology of
any complex identifying with that row.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy.InitialCouple

/-- Compute a homology group by specifying cycles and an exact quotient. -/
def edgeHomologyData (S : ShortComplex Ab.{u}) {K H : Ab.{u}}
    (i : K ⟶ S.X₂) (d : S.X₁ ⟶ K) (π : K ⟶ H)
    (hi : Function.Injective i) (hi' : Function.Exact i S.g)
    (hd : d ≫ i = S.f) (hπ : Function.Surjective π) (hπ' : Function.Exact d π) :
    S.LeftHomologyData := by
  have zi : i ≫ S.g = 0 := ConcreteCategory.hom_ext _ _ hi'.apply_apply_eq_zero
  have mi : Mono i := (AddCommGrpCat.mono_iff_injective _).mpr hi
  have hk : IsLimit (KernelFork.ofι i zi) :=
    ((ShortComplex.ab_exact_iff_function_exact (ShortComplex.mk i S.g zi)).mpr hi').fIsKernel
  have e : hk.lift (KernelFork.ofι S.f S.zero) = d := by
    rw [← cancel_mono i, hd]
    exact hk.fac (KernelFork.ofι S.f S.zero) WalkingParallelPair.zero
  have zπ : hk.lift (KernelFork.ofι S.f S.zero) ≫ π = 0 := by
    rw [e]
    exact ConcreteCategory.hom_ext _ _ hπ'.apply_apply_eq_zero
  have ep : Epi π := (AddCommGrpCat.epi_iff_surjective _).mpr hπ
  refine ⟨K, H, i, π, zi, hk, zπ, ?_⟩
  have he : (ShortComplex.mk _ _ zπ).Exact := by
    apply (ShortComplex.ab_exact_iff_function_exact _).mpr
    change Function.Exact (hk.lift (KernelFork.ofι S.f S.zero)) π
    rw [e]
    exact hπ'
  exact he.gIsCokernel

variable (C : InitialCouple.{u})

/-- Vanishing of the page off the bottom row. -/
def Concentrated : Prop := ∀ p q, IsZero (C.E p (q + 1))

variable {C} (h : C.Concentrated) (p q : ℕ)

include h in
theorem Concentrated.surjective_i : Function.Surjective (C.i p q) := by
  have := AddCommGrpCat.subsingleton_of_isZero (h p q)
  exact fun x => (C.ij p q x).mp (Subsingleton.elim _ _)

include h in
theorem Concentrated.injective_i : Function.Injective (C.i p (q + 1)) := by
  have := AddCommGrpCat.subsingleton_of_isZero (h p q)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := (C.ki p (q + 1) x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

/-- Above the bottom row each connecting map is an isomorphism. -/
def Concentrated.stepIso (h : C.Concentrated) (p q : ℕ) :
    C.D (p + 1) (q + 1) ≅ C.D p (q + 2) :=
  (AddEquiv.ofBijective (C.i p (q + 1))
    ⟨h.injective_i p q, h.surjective_i p (q + 1)⟩).toAddCommGrpIso

/-- The iterated connecting isomorphisms identify the first positive
internal group of a column with the abutment in that total degree. -/
def Concentrated.shiftIso (h : C.Concentrated) :
    ∀ p q, C.D (p + q) 1 ≅ C.D p (q + 1)
  | _, 0 => Iso.refl _
  | p, q + 1 =>
    eqToIso (congrArg (fun k => C.D k 1) (show p + (q + 1) = p + 1 + q by omega)) ≪≫
      h.shiftIso (p + 1) q ≪≫ h.stepIso p q

variable (C) (K : CochainComplex Ab.{u} ℕ)

/-- An identification of the bottom row and its differential with a cochain complex. -/
structure BottomRow where
  /-- Identification term by term. -/
  e : ∀ p, C.E p 0 ≃+ K.X p
  /-- Compatibility with the first differential. -/
  d : ∀ p x, e (p + 1) (C.j (p + 1) 0 (C.k p 0 x)) = K.d p (p + 1) (e p x)

namespace BottomRow

variable {C K} (B : BottomRow C K)

/-- The cycles given by the internal group in degree zero. -/
abbrev cycles (p : ℕ) : C.D p 0 ⟶ K.X p :=
  AddCommGrpCat.ofHom ((B.e p).toAddMonoidHom.comp (C.j p 0))

/-- The differential into the internal group of cycles. -/
abbrev boundary (p : ℕ) : K.X p ⟶ C.D (p + 1) 0 :=
  AddCommGrpCat.ofHom ((C.k p 0).comp (B.e p).symm.toAddMonoidHom)

theorem cycles_exact : Function.Exact (B.cycles p) (K.d p (p + 1)) := by
  intro x
  obtain ⟨y, rfl⟩ := (B.e p).surjective x
  rw [← B.d, map_eq_zero_iff _ (B.e (p + 1)).injective,
    map_eq_zero_iff _ (C.j_zero _), C.jk]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg (B.e p) hz⟩,
    fun ⟨z, hz⟩ => ⟨z, (B.e p).injective hz⟩⟩

theorem boundary_cycles : B.boundary p ≫ B.cycles (p + 1) = K.d p (p + 1) := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨y, rfl⟩ := (B.e p).surjective x
  change B.e (p + 1) (C.j (p + 1) 0 (C.k p 0 ((B.e p).symm (B.e p y)))) = _
  rw [AddEquiv.symm_apply_apply, B.d]

theorem boundary_exact : Function.Exact (B.boundary p) (C.i p 0) := by
  intro x
  rw [C.ki]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨B.e p y, ?_⟩
    change C.k p 0 ((B.e p).symm (B.e p y)) = _
    rw [AddEquiv.symm_apply_apply]
  · exact fun ⟨y, hy⟩ => ⟨(B.e p).symm y, hy⟩

/-- Degree-zero cycles already compute the edge group, with no
vanishing assumption on the higher rows. -/
def homologyZeroData : (K.sc' ((ComplexShape.up ℕ).prev 0) 0 1).LeftHomologyData := by
  refine edgeHomologyData _ (B.cycles 0) 0 (𝟙 _)
    ((B.e 0).injective.comp (C.j_zero 0)) (B.cycles_exact 0) ?_ (fun x => ⟨x, rfl⟩) ?_
  · rw [zero_comp]
    exact (K.shape _ 0 (Nat.succ_ne_zero _)).symm
  · intro x
    exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

/-- The edge isomorphism in degree zero. -/
def homologyZeroIso : K.homology 0 ≅ C.D 0 0 :=
  K.homologyIsoSc' ((ComplexShape.up ℕ).prev 0) 0 1 rfl (CochainComplex.next ℕ _) ≪≫
    B.homologyZeroData.homologyIso

/-- Positive-degree homology data with connecting map as projection. -/
def homologyData (h : C.Concentrated) (p : ℕ) : (K.sc' p (p + 1) (p + 2)).LeftHomologyData :=
  edgeHomologyData _ (B.cycles (p + 1)) (B.boundary p) (AddCommGrpCat.ofHom (C.i p 0))
    ((B.e (p + 1)).injective.comp (C.j_zero (p + 1))) (B.cycles_exact (p + 1))
    (B.boundary_cycles p) (h.surjective_i p 0) (B.boundary_exact p)

/-- The bottom row computes the abutment in all positive degrees. -/
def homologyIso (h : C.Concentrated) (p : ℕ) : K.homology (p + 1) ≅ C.D 0 (p + 1) :=
  K.homologyIsoSc' p (p + 1) (p + 2) (CochainComplex.prev_nat_succ p)
    (CochainComplex.next ℕ _) ≪≫
  (B.homologyData h p).homologyIso ≪≫
  eqToIso (congrArg (fun k => C.D k 1) (Nat.zero_add p).symm) ≪≫ h.shiftIso 0 p

end BottomRow

end EtaleHomotopy.InitialCouple
