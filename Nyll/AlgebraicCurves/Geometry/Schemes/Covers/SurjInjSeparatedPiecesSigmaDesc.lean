/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.PtSigmaNatEqCompSigmaInj
import StacksFrontier.AlgebraicGeometry.Limits.CoproductUniversal
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FpqcDescent

/-! # Representability on the coproduct of Hilbert strata

A test point in the coproduct cuts its source into affine clopens.
Universality of coproducts identifies the ambient base change and every
family with the sums of their restrictions. Consequently all inverse
constructions and comparisons can be made on the fixed polynomial strata.
-/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra TopologicalSpace

namespace AlgebraicGeometry

namespace HilbertStrata

variable {R A : Type u} [CommRing R] [CommRing A] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of R)} {s : Spec (.of A) ⟶ Spec (.of R)}
  {L : X.Modules} {C : Index → Scheme.{u}} {π : ∀ P, C P ⟶ Spec (.of R)}

/-- The point classification hypotheses on an individual summand. -/
structure Represents (M : Pieces f L π) : Prop where
  /-- Every point classifies some family with the specified polynomial. -/
  onto : ∀ {A : Type u} [CommRing A] {s : Spec (.of A) ⟶ Spec (.of R)}
    (P : Index) (x : SchemeHomOver s (π P)),
    ∃ (F : Family f s) (h : F.Constant L P), M.point P F h = x
  /-- Families classified by the same point are isomorphic over the ambient space. -/
  unique : ∀ {A : Type u} [CommRing A] {s : Spec (.of A) ⟶ Spec (.of R)}
    (P : Index) (F G : Family f s) (h : F.Constant L P) (k : G.Constant L P),
    M.point P F h = M.point P G k → ∃ e : F.Z ≅ G.Z, e.hom ≫ G.i = F.i

namespace Partition

variable (D : Partition A)

/-- Pull back the partition by an arbitrary morphism, using Stacks' universal colimit. -/
theorem pulled {Y : Scheme.{u}} (p : Y ⟶ Spec (.of A))
    {Z : Index → Scheme.{u}} (e : ∀ P, Z P ⟶ Y)
    (q : ∀ P, Z P ⟶ Spec (.of (D.ring P)))
    (h : ∀ P, IsPullback (e P) (q P) p (D.j P)) :
    IsIso (Sigma.desc e) := by
  obtain ⟨colim⟩ := (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk _ D.j)).mpr D.iso
  apply (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk Y e)).mp
  exact isUniversalColimit_of_isColimit_cofan colim (Cofan.mk Y e)
    (Discrete.natTrans fun i => q i.as)
    p (by
      apply NatTrans.ext
      funext i
      exact (h i.as).w.symm) (.of_discrete _) fun i => h i.as

/-- Assemble the closed family by applying the coproduct map to all embeddings. -/
theorem assemble (G : ∀ P, Family f (D.j P ≫ s)) :
    ∃ F : Family f s, ∀ P, F.Along (G P) (D.j P) := by
  let u (P : Index) : SchemeHomOver (D.j P ≫ s) s := ⟨D.j P, rfl⟩
  let j (P : Index) := RelPicard.baseChangeSnd f (u P)
  let leg (P : Index) := (G P).i
  let z (P : Index) := (G P).base
  let Y (P : Index) := (G P).Z
  have := D.iso
  have : IsIso (Sigma.desc j) := D.pulled (pullback.snd f s) j
    (fun P => pullback.snd f (D.j P ≫ s)) fun P => RelPicard.isPullback_baseChangeSnd f (u P)
  let i : (∐ Y) ⟶ pullback f s := Limits.Sigma.map leg ≫ Sigma.desc j
  have onPiece (P : Index) : Sigma.ι Y P ≫ i = leg P ≫ j P := by
    unfold i
    rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc]
  have hov : i ≫ pullback.snd f s = Limits.Sigma.map z ≫ Sigma.desc D.j := by
    apply Sigma.hom_ext
    intro P
    rw [← Category.assoc, onPiece, Category.assoc, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
    exact (congrArg (leg P ≫ ·) (RelPicard.baseChangeSnd_over_test f (u P))).trans
      (Category.assoc _ _ _).symm
  have : IsClosedImmersion (Limits.Sigma.map leg) :=
    (IsZariskiLocalAtTarget.sigmaMap_iff leg @IsClosedImmersion).mpr fun P => (G P).closed
  have := Stacks.Descent.flat_isZariskiLocalAtTarget.{u}
  have := Stacks.Descent.locallyOfFinitePresentation_isZariskiLocalAtTarget.{u}
  have : Flat (Limits.Sigma.map z) :=
    (IsZariskiLocalAtTarget.sigmaMap_iff z @Flat).mpr fun P => (G P).flat
  have : LocallyOfFinitePresentation (Limits.Sigma.map z) :=
    (IsZariskiLocalAtTarget.sigmaMap_iff z @LocallyOfFinitePresentation).mpr fun P => (G P).fp
  have cart : IsPullback (𝟙 (∐ Y)) (Limits.Sigma.map z)
      (i ≫ pullback.snd f s) (Sigma.desc D.j) :=
    IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans hov⟩
  refine ⟨⟨_, i, inferInstanceAs (IsClosedImmersion (Limits.Sigma.map leg ≫ Sigma.desc j)),
    by rw [hov]; infer_instance, by rw [hov]; infer_instance⟩, fun P =>
    ⟨Sigma.ι Y P, ?_, ?_⟩⟩
  · have h := (Scheme.isPullback_sigmaι_sigmaMap z P).flip.paste_horiz cart
    rw [Category.comp_id, Sigma.ι_comp_desc] at h
    exact h
  · change Sigma.ι Y P ≫ i ≫ pullback.fst f s = _
    rw [← Category.assoc, onPiece, Category.assoc]
    exact congrArg (leg P ≫ ·) (RelPicard.baseChangeSnd_over_curve f (u P))

/-- An isomorphism between the restrictions on every stratum determines
an isomorphism of the embedded families. -/
theorem compare (F G : Family f s)
    (h : ∀ P, ∃ (E : Family f (D.j P ≫ s)) (H : Family f (D.j P ≫ s)),
      F.Along E (D.j P) ∧ G.Along H (D.j P) ∧ ∃ v : E.Z ≅ H.Z, v.hom ≫ H.i = E.i) :
    ∃ e : F.Z ≅ G.Z, e.hom ≫ G.i = F.i := by
  have data (P : Index) : ∃ (Y : Scheme.{u}) (a : Y ⟶ F.Z) (b : Y ⟶ G.Z)
      (z : Y ⟶ Spec (.of (D.ring P))), IsPullback a z F.base (D.j P) ∧
        IsPullback b z G.base (D.j P) ∧ b ≫ G.i = a ≫ F.i := by
    obtain ⟨E, H, ⟨a, ha, ax⟩, ⟨b, hb, bx⟩, v, hv⟩ := h P
    have comp (W : Scheme.{u}) (k : pullback f (D.j P ≫ s) ⟶ W) :
        v.hom ≫ H.i ≫ k = E.i ≫ k := by rw [← Category.assoc, hv]
    have iso : IsPullback v.hom E.base H.base (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨(comp _ _).trans (Category.comp_id _).symm⟩
    have cart := iso.paste_horiz hb
    rw [Category.id_comp] at cart
    refine ⟨E.Z, a, v.hom ≫ b, E.base, ha, cart, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc _ G.i, Category.assoc _ F.i, Category.assoc]
      exact (congrArg (v.hom ≫ ·) bx).trans ((comp _ _).trans ax.symm)
    · rw [Category.assoc _ G.i, Category.assoc _ F.i]
      exact cart.w.trans ha.w.symm
  choose Y a b z ha hb eq using data
  have := D.pulled F.base a z ha
  have := D.pulled G.base b z hb
  refine ⟨(asIso (Sigma.desc a)).symm ≪≫ asIso (Sigma.desc b), ?_⟩
  change (inv (Sigma.desc a) ≫ Sigma.desc b) ≫ G.i = F.i
  apply (cancel_epi (Sigma.desc a)).mp
  rw [Category.assoc, IsIso.hom_inv_id_assoc]
  apply Sigma.hom_ext
  intro P
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, eq]

end Partition

variable {M : Pieces f L π} (T : Classifier M)

namespace Classifier

theorem onto (rep : Represents M) (x : SchemeHomOver s (Sigma.desc π)) :
    ∃ F : Family f s, T.point F = x := by
  obtain ⟨closed, disjoint, cover, _, _⟩ :=
    Scheme.isClopen_preimage_sigmaInj_and_existsUnique_lift_of_hom_sigma C x.val
  let D : Partition A :=
    ⟨fun P => x.val ⁻¹ᵁ (Sigma.ι C P).opensRange, closed, disjoint, cover⟩
  have localPoint (P : Index) :
      ∃ G : Family f (D.j P ≫ s), (T.point G).val = D.j P ≫ x.val := by
    have sub : Set.range (D.j P ≫ x.val) ⊆ Set.range (Sigma.ι C P) := by
      rintro _ ⟨y, rfl⟩
      exact D.member P y
    let v := IsOpenImmersion.lift (Sigma.ι C P) (D.j P ≫ x.val) sub
    have eq : v ≫ Sigma.ι C P = D.j P ≫ x.val := IsOpenImmersion.lift_fac _ _ _
    have hw : v ≫ π P = D.j P ≫ s := by
      rw [← Sigma.ι_comp_desc π P, ← Category.assoc, eq, Category.assoc, x.property]
    obtain ⟨G, h, hp⟩ := rep.onto P (show SchemeHomOver (D.j P ≫ s) (π P) from ⟨v, hw⟩)
    refine ⟨G, ?_⟩
    rw [T.fixed P G h, hp]
    exact eq
  choose G eq using localPoint
  obtain ⟨F, h⟩ := D.assemble G
  refine ⟨F, Subtype.ext (D.ext fun P => ?_)⟩
  exact (T.natural F (G P) ⟨D.j P, rfl⟩ (h P)).symm.trans (eq P)

theorem detects (line : Scheme.Modules.IsInvertible L)
    (embed : Scheme.Modules.ClosedImmersionBySections L f)
    (F : Family f s) (x : Spec (.of A)) (P : Index) :
    (T.point F).val x ∈ (Sigma.ι C P).opensRange ↔ F.AtPrime L x P := by
  obtain ⟨D, spec⟩ := stratify F line embed
  obtain ⟨Q, hx⟩ := Opens.mem_iSup.mp
    (show x ∈ ⨆ Q, D.U Q by rw [D.cover]; trivial)
  have test := (spec Q x).mp hx
  have hit : (T.point F).val x ∈ (Sigma.ι C Q).opensRange := by
    obtain ⟨G, h⟩ := F.restrict (D.j Q)
    have c : G.Constant L Q := (G.constant_iff L Q).mpr fun y =>
      Family.transport L h y ((spec Q _).mp (D.member Q y))
    have member : x ∈ Set.range (D.j Q) := (D.affine Q).opensRange_fromSpec.ge hx
    obtain ⟨y, rfl⟩ := member
    have eq : D.j Q ≫ (T.point F).val = (M.point Q G c).val ≫ Sigma.ι C Q :=
      (T.natural F G ⟨D.j Q, rfl⟩ h).symm.trans (T.fixed Q G c)
    exact ⟨_, congrArg (fun a : Spec (.of (D.ring Q)) ⟶ ∐ C => a y) eq.symm⟩
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := hit
    have pq : P = Q := congrArg Sigma.fst ((sigmaι_eq_iff C P Q v w).mp (hv.trans hw.symm))
    exact pq.symm ▸ test
  · intro hp
    exact (F.atPrime_unique L test hp) ▸ hit

theorem injective (rep : Represents M) (line : Scheme.Modules.IsInvertible L)
    (embed : Scheme.Modules.ClosedImmersionBySections L f)
    (F G : Family f s) (eq : T.point F = T.point G) :
    ∃ e : F.Z ≅ G.Z, e.hom ≫ G.i = F.i := by
  obtain ⟨D, spec⟩ := stratify F line embed
  apply D.compare
  intro P
  obtain ⟨E, he⟩ := F.restrict (D.j P)
  obtain ⟨H, hh⟩ := G.restrict (D.j P)
  have ce : E.Constant L P := (E.constant_iff L P).mpr fun y =>
    Family.transport L he y ((spec P _).mp (D.member P y))
  have ch : H.Constant L P := by
    apply (H.constant_iff L P).mpr
    intro y
    apply Family.transport L hh
    rw [← T.detects line embed G, ← eq, T.detects line embed F]
    exact (spec P _).mp (D.member P y)
  let u : SchemeHomOver (D.j P ≫ s) s := ⟨D.j P, rfl⟩
  refine ⟨E, H, he, hh, rep.unique P E H ce ch ?_⟩
  apply Subtype.ext
  apply (cancel_mono (Sigma.ι C P)).mp
  rw [← T.fixed P E ce, ← T.fixed P H ch, T.natural F E u he, T.natural G H u hh, eq]

end Classifier

end HilbertStrata

open HilbertStrata

theorem surj_inj_isSeparated_sigmaDesc_of_represents_hilbertPolynomial
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    {L : X.Modules} (line : Scheme.Modules.IsInvertible L)
    (embed : Scheme.Modules.ClosedImmersionBySections L f)
    {C : Index → Scheme.{u}} {π : ∀ P, C P ⟶ Spec (.of R)}
    (M : Pieces f L π) (rep : Represents M)
    (proper : ∀ P, IsProper (π P)) (fp : ∀ P, LocallyOfFinitePresentation (π P))
    (T : Classifier M) :
    (∀ {A : Type u} [CommRing A] {s : Spec (.of A) ⟶ Spec (.of R)}
      (x : SchemeHomOver s (Sigma.desc π)), ∃ F : Family f s, T.point F = x) ∧
    (∀ {A : Type u} [CommRing A] {s : Spec (.of A) ⟶ Spec (.of R)}
      (F G : Family f s), T.point F = T.point G → ∃ e : F.Z ≅ G.Z, e.hom ≫ G.i = F.i) ∧
    IsSeparated (Sigma.desc π) ∧ LocallyOfFinitePresentation (Sigma.desc π) ∧
    ∀ P : Index, ∃ U : (∐ C).Opens, IsClosed (U : Set ↥(∐ C)) ∧
      QuasiCompact (U.ι ≫ Sigma.desc π) ∧
      ∀ {A : Type u} [CommRing A] {s : Spec (.of A) ⟶ Spec (.of R)} (F : Family f s),
        Set.range (T.point F).val ⊆ (U : Set ↥(∐ C)) ↔ F.Constant L P := by
  have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (P := @LocallyOfFinitePresentation) (Q := RingHom.FinitePresentation)
  refine ⟨fun x => T.onto rep x, fun F G => T.injective rep line embed F G,
    isSeparated_sigmaDesc_of_forall_isSeparated C π (fun P => (proper P).toIsSeparated),
    IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFinitePresentation) fp, ?_⟩
  intro P
  have closed := (Scheme.isClopen_preimage_sigmaInj_and_existsUnique_lift_of_hom_sigma
    C (𝟙 (∐ C))).1 P
  refine ⟨(Sigma.ι C P).opensRange, closed, ?_, ?_⟩
  · rw [← Scheme.Hom.isoOpensRange_inv_comp_assoc, Sigma.ι_comp_desc]
    have := proper P
    infer_instance
  · intro A _ s F
    rw [F.constant_iff L P, Set.range_subset_iff]
    exact forall_congr' fun x => T.detects line embed F x P

end AlgebraicGeometry

end
