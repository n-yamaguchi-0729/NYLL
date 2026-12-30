/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.FpqcCoequalizer

/-!
# Fpqc-local coequalizers of schemes

An fpqc cover detects whether a morphism of schemes is a coequalizer, provided
the asserted coequalizer property holds both over every member of the cover and
over every pairwise overlap.  This is
[Stacks Project, Tag 0BMN](https://stacks.math.columbia.edu/tag/0BMN).
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

/--
Let `a, b : X ⟶ Y` be morphisms coequalized by `c : Y ⟶ Z`.  If an fpqc
cover `π i : Zᵢ i ⟶ Z` makes the base change of `c` a coequalizer over every
`Zᵢ i` and every pairwise overlap `Zᵢ i ×_Z Zᵢ j`, then `c` is the
coequalizer of `a` and `b`.
-/
@[stacks 0BMN]
theorem isColimit_cofork_of_fpqc_local
    {X Y Z : Scheme.{u}} {a b : X ⟶ Y} {c : Y ⟶ Z}
    (hc : a ≫ c = b ≫ c)
    {ι : Type v} (Zᵢ : ι → Scheme.{u}) (π : (i : ι) → Zᵢ i ⟶ Z)
    (hπ : Presieve.ofArrows Zᵢ π ∈ fpqcPrecoverage Z)
    (hlocal : ∀ i,
      Nonempty
        (IsColimit
          (Cofork.ofπ
            (f := pullback.map (π i) (a ≫ c) (π i) c
              (𝟙 _) a (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
              (Category.comp_id _))
            (g := pullback.map (π i) (a ≫ c) (π i) c
              (𝟙 _) b (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
              (by simpa only [Category.comp_id] using hc))
            (pullback.fst (π i) c) (by
              simp only [pullback.map, pullback.lift_fst]))))
    (hoverlap : ∀ i j,
      let q : pullback (π i) (π j) ⟶ Z :=
        pullback.fst (π i) (π j) ≫ π i
      Nonempty
        (IsColimit
          (Cofork.ofπ
            (f := pullback.map q (a ≫ c) q c
              (𝟙 _) a (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
              (Category.comp_id _))
            (g := pullback.map q (a ≫ c) q c
              (𝟙 _) b (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
              (by simpa only [Category.comp_id] using hc))
            (pullback.fst q c) (by
              simp only [pullback.map, pullback.lift_fst])))) :
    Nonempty (IsColimit (Cofork.ofπ c hc)) := by
  have swapCofork {T : Scheme.{u}} (q : T ⟶ Z)
      (h : Nonempty (IsColimit
        (Cofork.ofπ
          (f := pullback.map q (a ≫ c) q c (𝟙 _) a (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp]) (Category.comp_id _))
          (g := pullback.map q (a ≫ c) q c (𝟙 _) b (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp])
            (by simpa only [Category.comp_id] using hc))
          (pullback.fst q c) (by simp only [pullback.map, pullback.lift_fst])))) :
      Nonempty (IsColimit (AlgebraicGeometry.baseChangeCofork a b c hc q)) := by
    obtain ⟨hl⟩ := h
    have commute (d : X ⟶ Y) (hd : d ≫ c = a ≫ c) :
        (pullbackSymmetry q (a ≫ c)).hom ≫ AlgebraicGeometry.baseChangeHom d (a ≫ c) c q hd =
          pullback.map q (a ≫ c) q c (𝟙 _) d (𝟙 _)
            (by rw [Category.comp_id, Category.id_comp])
            (by simpa only [Category.comp_id] using hd.symm) ≫ (pullbackSymmetry q c).hom := by
      apply pullback.hom_ext
      · simp only [Category.assoc, AlgebraicGeometry.baseChangeHom, pullback.map, pullback.lift_fst,
          pullback.lift_snd, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_fst_assoc]
      · simp only [Category.assoc, AlgebraicGeometry.baseChangeHom, pullback.map, pullback.lift_snd,
          pullback.lift_fst, pullbackSymmetry_hom_comp_snd, Category.comp_id]
    refine ⟨Cofork.isColimitOfIsos _ hl (AlgebraicGeometry.baseChangeCofork a b c hc q)
      (pullbackSymmetry q (a ≫ c)) (pullbackSymmetry q c) (Iso.refl _)
      (commute a rfl) (commute b hc.symm) ?_⟩
    · change (pullbackSymmetry q c).inv ≫ pullback.fst q c ≫ 𝟙 T = pullback.snd c q
      rw [Category.comp_id, pullbackSymmetry_inv_comp_fst]
  exact AlgebraicGeometry.isColimit_cofork_of_fpqc a b c hc Zᵢ π hπ
    (fun i => swapCofork (π i) (hlocal i))
    (fun i j => swapCofork (pullback.fst (π i) (π j) ≫ π i) (hoverlap i j))

end AlgebraicGeometry.Scheme
