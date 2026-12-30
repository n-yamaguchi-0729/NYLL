/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.ComapTransition

/-! # Frame ratios under pullback and refinement

The two iterated frames have the same comparison with pullback along
the map of chart domains. Apply the square computation to both frames,
using the whole source as the chart for the global trivialisation.
-/

public noncomputable section

open CategoryTheory
universe u
namespace AlgebraicGeometry.Scheme.Modules
open TrivialisationTransport

namespace RefinementSquare
variable {X X' Y Y' A B C D : Scheme.{u}}

/-- A chosen frame transported through a commutative square. -/
private def transport (M : X.Modules) (h : X' ⟶ X)
    (a : A ⟶ X) (b : B ⟶ X') (k : B ⟶ A) (e : k ≫ a = b ≫ h)
    (t : (pullback a).obj M ≅ SheafOfModules.unit A.ringCatSheaf) :
    (pullback b).obj ((pullback h).obj M) ≅ SheafOfModules.unit B.ringCatSheaf :=
  (pullbackComp b h).app M ≪≫ (pullbackCongr e.symm).app M ≪≫
    ((pullbackComp k a).app M).symm ≪≫ (pullback k).mapIso t ≪≫ pullbackUnitIso k

private theorem asRestriction (M : X.Modules) (h : X' ⟶ X)
    (a : A ⟶ X) (b : B ⟶ X') (k : B ⟶ A) (e : k ≫ a = b ≫ h)
    (t : (pullback a).obj M ≅ SheafOfModules.unit A.ringCatSheaf) :
    transport M h a b k e t = (pullbackComp b h).app M ≪≫
      restrictTrivialisation M a (b ≫ h) k e t := by
  have flip {u v : B ⟶ X} (p : u = v) :
      (pullbackCongr p.symm).app M = ((pullbackCongr p).app M).symm := by
    cases p
    apply Iso.ext
    rfl
  unfold transport
  rw [flip] <;> rfl

private theorem direct (M : X.Modules) (h : X' ⟶ X) (b : B ⟶ X')
    (t : (pullback h).obj M ≅ SheafOfModules.unit X'.ringCatSheaf) :
    transport M h h b b rfl t = (pullback b).mapIso t ≪≫ pullbackUnitIso b := by
  unfold transport
  rw [show (pullbackCongr (rfl : b ≫ h = b ≫ h)).app M = Iso.refl _ by apply Iso.ext; rfl]
  apply Iso.ext
  let e := (pullbackComp b h).app M
  let u := ((pullback b).mapIso t ≪≫ pullbackUnitIso b).hom
  exact (congrArg (e.hom ≫ ·) (Category.id_comp (e.inv ≫ u))).trans
    (e.hom_inv_id_assoc u)

private def commonSource (M : X.Modules) (h : X' ⟶ X) (g : Y ⟶ X) (g' : Y' ⟶ X')
    (c : C ⟶ Y) (d : D ⟶ Y') (q : D ⟶ C) (H : q ≫ c ≫ g = (d ≫ g') ≫ h) :=
  (pullbackComp d g').app ((pullback h).obj M) ≪≫
    (pullbackComp (d ≫ g') h).app M ≪≫
    ((pullbackComp q (c ≫ g)).app M ≪≫ (pullbackCongr H).app M).symm ≪≫
    (pullback q).mapIso ((pullbackComp c g).app M).symm

private theorem square (M : X.Modules) (h : X' ⟶ X) (g : Y ⟶ X) (g' : Y' ⟶ X')
    (c : C ⟶ Y) (d : D ⟶ Y') (q : D ⟶ C) (H : q ≫ c ≫ g = (d ≫ g') ≫ h)
    (a : A ⟶ X) (b : B ⟶ X') (k : B ⟶ A) (e : k ≫ a = b ≫ h)
    (l : D ⟶ B) (el : l ≫ b = d ≫ g') (m : C ⟶ A) (em : m ≫ a = c ≫ g)
    (comm : q ≫ m = l ≫ k) (t : (pullback a).obj M ≅ SheafOfModules.unit A.ringCatSheaf) :
    transport ((pullback h).obj M) g' b d l el (transport M h a b k e t) =
      commonSource M h g g' c d q H ≪≫
        (pullback q).mapIso (transport M g a c m em t) ≪≫ pullbackUnitIso q := by
  have endMap : (l ≫ k) ≫ a = (d ≫ g') ≫ h := by rw [← comm, Category.assoc, em, H]
  rw [asRestriction, asRestriction, asRestriction,
    restrictTrivialisation_pullback h M a b k e t _ l el endMap,
    restrictTrivialisation_comp M a _ m em t q _ H _ comm endMap]
  have cancelMap {P Q S : C.Modules} {T : D.Modules} (u : P ≅ Q) (v : Q ⟶ S)
      (w : (pullback q).obj S ⟶ T) :
      (pullback q).map u.inv ≫ (pullback q).map (u.hom ≫ v) ≫ w =
        (pullback q).map v ≫ w := by
    rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]
  apply Iso.ext
  simp only [commonSource, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc]
  symm
  refine congrArg (fun z => ((pullbackComp d g').app ((pullback h).obj M)).hom ≫ z) ?_
  refine congrArg (fun z => ((pullbackComp (d ≫ g') h).app M).hom ≫ z) ?_
  refine congrArg (fun z =>
    ((pullbackComp q (c ≫ g)).app M ≪≫ (pullbackCongr H).app M).inv ≫ z) ?_
  exact cancelMap ((pullbackComp c g).app M)
    (M.restrictTrivialisation a (c ≫ g) m em t).hom (pullbackUnitIso q).hom

end RefinementSquare
open RefinementSquare

theorem unitAutSection_comap_refinement_eq_appLE
    {X X' X₀ X₀' : Scheme.{u}}
    (g : X₀ ⟶ X) [IsAffineHom g] (g' : X₀' ⟶ X') [IsAffineHom g']
    (h : X' ⟶ X) (h₀ : X₀' ⟶ X₀) (hh₀ : h₀ ≫ g = g' ≫ h)
    (𝒰 : X.OrderedAffineCover) (𝒲 : X'.OrderedAffineCover) (lam : 𝒲.ι → 𝒰.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒰.U (lam w))
    (M : X.Modules) (τ : Scheme.Modules.CechTrivialisation 𝒰 M)
    (τ' : Scheme.Modules.CechTrivialisation 𝒲 ((Scheme.Modules.pullback h).obj M))
    (w : 𝒲.ι) (hτ' : τ' w = (((Scheme.Modules.pullbackComp (𝒲.U w).ι h).app M) ≪≫
          ((Scheme.Modules.pullbackCongr
              (show (𝒲.U w).ι ≫ h = (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w))) ≫ (𝒰.U (lam w)).ι by
                rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι])).app
                  M) ≪≫
          ((Scheme.Modules.pullbackComp (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w))) (𝒰.U (lam
            w)).ι).app M).symm ≪≫
          (Scheme.Modules.pullback (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w)))).mapIso (τ (lam w)) ≪≫
          Scheme.Modules.pullbackUnitIso (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w)))))
    (φ₀ : (Scheme.Modules.pullback g).obj M ≅ (SheafOfModules.unit (J :=
      _root_.Opens.grothendieckTopology (X₀ : TopCat)) X₀.ringCatSheaf)) :
    Scheme.Modules.unitAutSection ((𝒲.preimage g').U w)
        ((τ'.comap g' w).symm ≪≫
          ((Scheme.Modules.pullback ((𝒲.preimage g').U w).ι).mapIso
            (((Scheme.Modules.pullbackComp g'
            h).app M) ≪≫
          ((Scheme.Modules.pullbackCongr hh₀.symm).app M) ≪≫
          ((Scheme.Modules.pullbackComp h₀ g).app M).symm ≪≫
          (Scheme.Modules.pullback h₀).mapIso φ₀ ≪≫
          Scheme.Modules.pullbackUnitIso h₀) ≪≫
            Scheme.Modules.pullbackUnitIso ((𝒲.preimage g').U w).ι)) =
      (h₀.appLE ((𝒰.preimage g).U (lam w)) ((𝒲.preimage g').U w)
          (show g' ⁻¹ᵁ 𝒲.U w ≤ h₀ ⁻¹ᵁ (g ⁻¹ᵁ 𝒰.U (lam w)) by
            rw [← Scheme.Hom.comp_preimage, hh₀, Scheme.Hom.comp_preimage]
            exact fun p hp => hlam w hp)).hom
        (Scheme.Modules.unitAutSection ((𝒰.preimage g).U (lam w))
          ((τ.comap g (lam w)).symm ≪≫
            ((Scheme.Modules.pullback ((𝒰.preimage g).U (lam w)).ι).mapIso φ₀ ≪≫
              Scheme.Modules.pullbackUnitIso ((𝒰.preimage g).U (lam w)).ι))) := by
  let a := (𝒰.U (lam w)).ι
  let b := (𝒲.U w).ι
  let c := ((𝒰.preimage g).U (lam w)).ι
  let d := ((𝒲.preimage g').U w).ι
  let k := X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w))
  let l := g' ∣_ 𝒲.U w
  let m := g ∣_ 𝒰.U (lam w)
  have e : k ≫ a = b ≫ h := by
    unfold k a b
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have el : l ≫ b = d ≫ g' := morphismRestrict_ι _ _
  have em : m ≫ a = c ≫ g := morphismRestrict_ι _ _
  have sub : (𝒲.preimage g').U w ≤ h₀ ⁻¹ᵁ (𝒰.preimage g).U (lam w) := by
    change g' ⁻¹ᵁ 𝒲.U w ≤ h₀ ⁻¹ᵁ (g ⁻¹ᵁ 𝒰.U (lam w))
    rw [← Scheme.Hom.comp_preimage, hh₀, Scheme.Hom.comp_preimage]
    exact g'.preimage_mono (hlam w)
  let q := h₀.resLE _ _ sub
  have along : q ≫ c = d ≫ h₀ := h₀.resLE_comp_ι sub
  have H : q ≫ c ≫ g = (d ≫ g') ≫ h := by
    rw [← Category.assoc, along, Category.assoc, hh₀, Category.assoc]
  have comm : q ≫ m = l ≫ k := by
    apply (cancel_mono a).mp
    erw [Category.assoc q m a, em, H, Category.assoc l k a, e, ← Category.assoc l b h, el]
    rfl
  have left := square M h g g' c d q H a b k e l el m em comm (τ (lam w))
  have right := square M h g g' c d q H g g' h₀ hh₀ d rfl c rfl along φ₀
  rw [direct, direct] at right
  have chart : τ' w = transport M h a b k e (τ (lam w)) := hτ'
  have base : τ.comap g (lam w) = transport M g a c m em (τ (lam w)) := rfl
  have changeChart : τ'.comap g' w =
      transport ((pullback h).obj M) g' b d l el (τ' w) := rfl
  rw [changeChart, chart, left, base]
  change unitAutSection _ (_ ≪≫ ((pullback d).mapIso (transport M h g g' h₀ hh₀ φ₀) ≪≫
    pullbackUnitIso d)) = _
  erw [right, ratio_map]
  exact ratio_resLE h₀ sub _

end AlgebraicGeometry.Scheme.Modules
