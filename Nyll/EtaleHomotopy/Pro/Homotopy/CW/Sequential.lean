/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Coherence
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Sequential

/-!
# Homotopy gluing for sequential colimits

A coherent family of left homotopy inverses descends to the colimit.
The resulting reverse comparison is again a levelwise homotopy
equivalence. Applying the construction a second time turns the
left inverse into a two-sided homotopy inverse.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits ContinuousMap
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.CW

variable {F G : ℕ ⥤ SSet.{u}} {c : Cocone (F ⋙ SSet.toTop)} {d : Cocone (G ⋙ SSet.toTop)}
  (hc : IsColimit c) (hd : IsColimit d)
  (hF : ∀ n, Mono (step F n)) (hG : ∀ n, Mono (step G n))
  (a : F ⋙ SSet.toTop ⟶ G ⋙ SSet.toTop) (ha : ∀ n, EquivMap (a.app n).hom)
  (f : c.pt ⟶ d.pt) (hf : ∀ n, c.ι.app n ≫ f = a.app n ≫ d.ι.app n)

include hc hd hF hG ha hf

private theorem sequential_left :
    ∃ b : G ⋙ SSet.toTop ⟶ F ⋙ SSet.toTop, (∀ n, EquivMap (b.app n).hom) ∧
      ∃ g : d.pt ⟶ c.pt, (∀ n, d.ι.app n ≫ g = b.app n ≫ c.ι.app n) ∧
        (g.hom.comp f.hom).Homotopic (ContinuousMap.id _) := by
  obtain ⟨s, hs⟩ := coherent a ha hF hG
  let b : G ⋙ SSet.toTop ⟶ F ⋙ SSet.toTop :=
    NatTrans.ofSequence (fun n ↦ (s n).g) (fun n ↦ (hs n).1)
  let d' := Cocone.mk c.pt (b ≫ c.ι)
  let g := hd.desc d'
  have hg (n : ℕ) : d.ι.app n ≫ g = b.app n ≫ c.ι.app n := hd.fac d' n
  refine ⟨b, fun n ↦ (s n).equiv (ha n), g, hg, Homotopic.symm ?_⟩
  let H (n : ℕ) : |F.obj n| ⟶ TopCat.of C(I, c.pt) :=
    TopCat.ofHom (transpose (Z := c.pt) (((s n).H.map
      (continuous_postcomp (c.ι.app n).hom)).toContinuousMap))
  have hH (n : ℕ) : SSet.toTop.map (step F n) ≫ H (n + 1) = H n := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ContinuousMap.ext fun t ↦ ?_
    change c.ι.app (n + 1) ((s (n + 1)).H t (SSet.toTop.map (step F n) x)) = _
    rw [(hs n).2]
    exact ConcreteCategory.congr_hom (c.w (homOfLE (Nat.le_succ n))) _
  let K : Cocone (F ⋙ SSet.toTop) := Cocone.mk (TopCat.of C(I, c.pt))
    (NatTrans.ofSequence H fun n ↦ (hH n).trans (Category.comp_id _).symm)
  let L := hc.desc K
  have hL (n : ℕ) (x : |F.obj n|) (t : I) :
      L (c.ι.app n x) t = c.ι.app n ((s n).H t x) :=
    congrArg (fun p : C(I, c.pt) ↦ p t) (ConcreteCategory.congr_hom (hc.fac K n) x)
  refine ⟨⟨⟨fun z ↦ L z.2 z.1, by fun_prop⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · obtain ⟨n, y, rfl⟩ := Types.jointly_surjective _ (isColimitOfPreserves (forget TopCat) hc) x
    exact (hL n y 0).trans (congrArg (c.ι.app n) (DFunLike.congr_fun (s n).H.source y))
  · obtain ⟨n, y, rfl⟩ := Types.jointly_surjective _ (isColimitOfPreserves (forget TopCat) hc) x
    refine (hL n y 1).trans ?_
    rw [(s n).H.target]
    have he : c.ι.app n ≫ f ≫ g = a.app n ≫ b.app n ≫ c.ι.app n := by
      rw [← Category.assoc, hf, Category.assoc, hg]
    exact (ConcreteCategory.congr_hom he y).symm

/-- A levelwise homotopy equivalence of sequences of realized monomorphisms
induces a homotopy equivalence of their colimits. -/
theorem sequential : EquivMap f.hom := by
  obtain ⟨b, hb, g, hg, h₁⟩ := sequential_left hc hd hF hG a ha f hf
  obtain ⟨_, _, _, _, h₂⟩ := sequential_left hd hc hG hF b hb g hg
  exact equivMap_of_left h₁ h₂

end EtaleHomotopy.CW
