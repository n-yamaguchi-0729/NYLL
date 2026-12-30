/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.IncidencePencil

/-!
# Smooth pencils with a prescribed member

A smooth member determines an affine neighbourhood of the origin on
which the proper incidence family is smooth. Keep the Cartesian square
of the distinguished member, and the common open where the pencil is
the graph of the ratio of its two defining sections.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits Topology

namespace AlgebraicGeometry

open GoodNeighbourhood

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- A smooth proper pencil equipped with its fibre over zero and its
identification with an open of the ambient variety away from the second
divisor. The set `Z` is the support of the second divisor on `X`. -/
structure SmoothPencil (p : X ⟶ Spec (.of k)) (j : Y ⟶ X) (Z : Set X) where
  /-- The allowed parameter values. -/
  U : (𝔸(ULift.{u} (Fin 1); Spec (.of k))).Opens
  /-- This parameter open is affine. -/
  affine : IsAffineOpen U
  /-- The marked parameter. -/
  b : Spec (.of k) ⟶ U.toScheme
  /-- The marked parameter is zero. -/
  origin_eq : b ≫ U.ι = origin 1
  /-- Total space over the allowed parameters. -/
  P : Scheme.{u}
  /-- The morphism to the parameter curve. -/
  π : P ⟶ U.toScheme
  /-- Properness needed for base change on torsion sheaves. -/
  proper : IsProper π
  /-- Smoothness needed for local constancy. -/
  smooth : Smooth π
  /-- Projection to the original variety. -/
  i : P ⟶ X
  /-- The pencil is defined over the original field. -/
  comm : i ≫ p = π ≫ U.ι ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k))
  /-- The given member embeds in the family. -/
  e : Y ⟶ P
  /-- Its map to the original variety is the given immersion. -/
  member : e ≫ i = j
  /-- The given member is the scheme-theoretic fibre. -/
  square : IsPullback e (j ≫ p) π b
  /-- The open on which the ratio of sections defines the parameter. -/
  W : Scheme.{u}
  /-- The graph of the ratio. -/
  v : W ⟶ P
  /-- The graph is an open in the total space. -/
  open_family : IsOpenImmersion v
  /-- Its projection is an open in the ambient variety. -/
  open_ambient : IsOpenImmersion (v ≫ i)
  /-- Over the pencil the complement of the graph lies over the second divisor. -/
  graph : Set.range v.base = i.base ⁻¹' Zᶜ

namespace SmoothPencil

section

variable {p : X ⟶ Spec (.of k)} {j : Y ⟶ X} {Z : Set X} (F : SmoothPencil p j Z)

/-- The parameter curve is integral because the chosen rational point
makes the open of the affine line nonempty. -/
theorem integralBase : IsIntegral F.U.toScheme := by
  have : Nonempty F.U.toScheme := Nonempty.map F.b.base inferInstance
  exact isIntegral_of_isOpenImmersion F.U.ι

/-- The base of the pencil has relative dimension one. -/
theorem smoothBase : SmoothOfRelativeDimension 1
    (F.U.ι ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k))) := by
  let τ := 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)
  have : SmoothOfRelativeDimension 1 τ := AffineSpace.smoothOfRelativeDimension_fin 1
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (F.U.ι ≫ τ))

/-- The complement of the axis in the distinguished member lies in the
graph. Its map to the ambient variety is the given restriction. -/
theorem exists_lift_off_axis {V : Scheme.{u}} (u : V ⟶ Y)
    (hu : Set.range u.base ⊆ j.base ⁻¹' Zᶜ) :
    ∃ a : V ⟶ F.W, u ≫ F.e = a ≫ F.v ∧ u ≫ j = a ≫ F.v ≫ F.i := by
  have := F.open_family
  have hr : Set.range (u ≫ F.e).base ⊆ Set.range F.v.base := by
    rw [F.graph]
    rintro _ ⟨x, rfl⟩
    change F.i ((u ≫ F.e) x) ∈ Zᶜ
    rw [← Scheme.Hom.comp_apply, Category.assoc, F.member]
    exact hu ⟨x, rfl⟩
  let a := IsOpenImmersion.lift F.v (u ≫ F.e) hr
  have ha : a ≫ F.v = u ≫ F.e := IsOpenImmersion.lift_fac _ _ _
  exact ⟨a, ha.symm, by rw [← Category.assoc, ha, Category.assoc, F.member]⟩

end

private theorem exists_affine_smooth_neighbourhood {P T : Scheme.{u}}
    (π : P ⟶ T) [IsProper π] [LocallyOfFinitePresentation π] (s : T)
    (hs : ∀ z : P, π z = s → z ∈ π.smoothLocus) :
    ∃ U : T.Opens, IsAffineOpen U ∧ s ∈ U ∧ Smooth (pullback.snd π U.ι) := by
  let O : T.Opens := ⟨(π.base '' (π.smoothLocus : Set P)ᶜ)ᶜ,
    (π.isClosedMap _ π.smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩
  have hsO : s ∈ O := by
    rintro ⟨z, hz, he⟩
    exact hz (hs z he)
  obtain ⟨U, hU, hsU, hUO⟩ := exists_isAffineOpen_mem_and_subset hsO
  refine ⟨U, hU, hsU, ?_⟩
  have h := IsPullback.of_hasPullback π U.ι
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,
    Scheme.Hom.smoothLocus_eq_preimage_of_isPullback h (Or.inr inferInstance)]
  refine eq_top_iff.mpr fun z _ => ?_
  have hmem : π (pullback.fst π U.ι z) ∈ U := by
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
    exact (Scheme.Opens.range_ι U).le ⟨_, rfl⟩
  by_contra hn
  exact hUO hmem ⟨_, hn, rfl⟩

private theorem exists_member_lift {P T : Scheme.{u}} (π : P ⟶ T)
    (e : Y ⟶ P) (q : Y ⟶ Spec (.of k)) (a : Spec (.of k) ⟶ T)
    (h : IsPullback e q π a) (U : T.Opens) (ha : ∀ x, a x ∈ U) :
    ∃ (b : Spec (.of k) ⟶ U.toScheme) (e' : Y ⟶ pullback π U.ι),
      b ≫ U.ι = a ∧ e' ≫ pullback.fst π U.ι = e ∧
        IsPullback e' q (pullback.snd π U.ι) b := by
  have hr : Set.range a.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact Set.range_subset_iff.mpr ha
  let b := IsOpenImmersion.lift U.ι a hr
  have hb : b ≫ U.ι = a := IsOpenImmersion.lift_fac _ _ _
  have hw : e ≫ π = (q ≫ b) ≫ U.ι := by rw [Category.assoc, hb, h.w]
  let e' := pullback.lift e (q ≫ b) hw
  have he : e' ≫ pullback.fst _ _ = e := pullback.lift_fst _ _ _
  refine ⟨b, e', hb, he, IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback π U.ι)⟩
  rwa [he, hb]

variable (p : X ⟶ Spec (.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension (d + 1) p]
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

include d in
/-- A smooth integral hyperplane section gives a smooth proper pencil
over an affine open of the line, with a specified second section. -/
theorem of_sections (s w : Γ(L, ⊤)) (hi : IsIntegral (zeroScheme X L s).subscheme)
    (hs : SmoothOfRelativeDimension d ((zeroScheme X L s).subschemeι ≫ p)) :
    Nonempty (SmoothPencil p (zeroScheme X L s).subschemeι (zeroScheme X L w).support) := by
  rw [← partialIdeal_singleton L s] at hi hs ⊢
  let u : Fin 1 → Γ(L, ⊤) := fun _ => s
  let D := partialIdeal L u 1
  let T := 𝔸(ULift.{u} (Fin 1); Spec (.of k))
  let τ : T ⟶ Spec (.of k) := T ↘ Spec (.of k)
  let pr := pullback.fst p τ
  let q := pullback.snd p τ
  have : Smooth p := SmoothOfRelativeDimension.smooth (d + 1) p
  have : IsLocallyNoetherian (pullback p τ) := LocallyOfFiniteType.isLocallyNoetherian (pr ≫ p)
  let I := partialIdeal _ (incidenceSection p L u w) 1
  let π := I.subschemeι ≫ q
  let i := I.subschemeι ≫ pr
  have hcomm : i ≫ p = π ≫ τ := by
    dsimp only [i, π, pr, q]
    rw [Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨t, ht, -, -, htπ⟩ := exists_smooth_incidence_origin p L d u w hs
  obtain ⟨U, hU, htU, hsm⟩ :=
    exists_affine_smooth_neighbourhood π t (fun z hz => (htπ z hz).1)
  obtain ⟨e, he, he'⟩ := exists_isPullback_incidence_origin p L u w
  obtain ⟨b, e', hb, he'ε, he'π⟩ := exists_member_lift π e (D.subschemeι ≫ p) (origin 1)
    he U (fun x => by rw [ht x]; exact htU)
  let V : X.Opens := ⟨((zeroScheme X L w).support : Set X)ᶜ,
    (zeroScheme X L w).support.isClosed.isOpen_compl⟩
  obtain ⟨j, hjo, hj, hjr⟩ := exists_isOpenImmersion_incidence p L u w V (fun _ h => h)
  have : IsOpenImmersion (j ≫ i) := by rw [show j ≫ i = V.ι from hj]; infer_instance
  let ε := pullback.fst π U.ι
  let v := pullback.snd j ε
  refine ⟨⟨U, hU, b, hb, _, pullback.snd π U.ι, inferInstance, hsm, ε ≫ i, ?_, e', ?_, he'π,
    _, v, inferInstance, ?_, ?_⟩⟩
  · rw [Category.assoc, hcomm, ← Category.assoc, pullback.condition, Category.assoc]
  · rw [← Category.assoc, he'ε]
    exact he'
  · rw [← Category.assoc, show v ≫ ε = pullback.fst j ε ≫ j from pullback.condition.symm,
      Category.assoc]
    infer_instance
  · rw [show v = pullback.snd j ε from rfl, Scheme.Pullback.range_snd, hjr]
    rfl

end SmoothPencil

end AlgebraicGeometry
