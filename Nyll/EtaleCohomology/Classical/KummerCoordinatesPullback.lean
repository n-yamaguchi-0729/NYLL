/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.KummerCoordinates
public import Nyll.EtaleCohomology.Classical.ConstantRootsOfUnityNaturality

/-!
# Kummer coordinates under specialization

Here the base ring and the residue field may have different
characteristics. Compatibility of the chosen roots in the two
coefficient rings is enough for naturality of the comparison
between constant coefficients and the Kummer kernel.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite
open Stacks.EtaleCohomology (smallEtaleBaseChange)
open EtaleFundamentalGroups.Cohomology

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

namespace EtaleCohomology.KummerCoordinates

variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
  (f : X ⟶ Y) (c : Y ⟶ Spec (.of R)) (p : X ⟶ Spec (.of S)) (φ : R →+* S)
  (h : f ≫ c = p ≫ Spec.map (CommRingCat.ofHom φ))
  {n : ℕ} {A : AddCommGrpCat.{u}}
  (χ : A ≃+ Additive (rootsOfUnity n R)) (δ : A ≃+ Additive (rootsOfUnity n S))
  (hd : ∀ a : A, φ (((χ a).toMul : Rˣ) : R) = (((δ a).toMul : Sˣ) : S))

private theorem pushforward_ext (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (b : (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj A ⟶
      (etaleAbelianPushforward f).obj G)
    (r : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A ⟶ G)
    (hb : ∀ (V : Y.Etale) (x : A),
      b.hom.app (op V) ((toSheafify Y.smallEtaleTopology
        ((Functor.const Y.Etaleᵒᵖ).obj A)).app (op V) x) =
      r.hom.app (op ((smallEtaleBaseChange f).obj V))
        ((toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)).app
          (op ((smallEtaleBaseChange f).obj V)) x)) :
    b = (etaleAbelianPullbackPushforwardAdjunction f).homEquiv _ _
      ((etaleAbelianPullbackConstantIso f).hom.app A) ≫ (etaleAbelianPushforward f).map r := by
  let CY := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj A
  let CX := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A
  let q : CY ⟶ (etaleAbelianPushforward f).obj CX :=
    (etaleAbelianPullbackPushforwardAdjunction f).homEquiv CY CX
      ((etaleAbelianPullbackConstantIso f).hom.app A)
  apply Sheaf.hom_ext
  apply sheafify_hom_ext Y.smallEtaleTopology _ _ ((etaleAbelianPushforward f).obj G).property
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  let V := U.unop
  let W := (smallEtaleBaseChange f).obj V
  let ηY : A ⟶ CY.obj.obj (op V) :=
    (toSheafify Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).obj A)).app (op V)
  let ηX : A ⟶ CX.obj.obj (op W) :=
    (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)).app (op W)
  have hq : ηY ≫ q.hom.app (op V) = ηX :=
    Sites.constantSheafCompLeftAdjointIso_hom_section f (etaleAbelianPullback f)
      (etaleAbelianPullbackPushforwardAdjunction f) A V
  have hqx : ηX x = q.hom.app (op V) (ηY x) := (ConcreteCategory.congr_hom hq x).symm
  exact (hb V x).trans (congrArg (r.hom.app (op W)) hqx)

include h hd

private theorem value_pullback (V : Y.Etale) (a : A) :
    (etaleMultiplicativeGroupToPushforward f).hom.app (op V) (value (map c χ) V a) =
      value (map p δ) ((smallEtaleBaseChange f).obj V) a := by
  rw [value_map, value_map]
  apply Additive.toMul.injective
  apply Units.ext
  let q := pullback.fst V.hom f
  let r := pullback.snd V.hom f
  have e : q ≫ (V.hom ≫ c) = (r ≫ p) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [← Category.assoc, show q ≫ V.hom = r ≫ f from pullback.condition,
      Category.assoc, h, Category.assoc]
  change (q.appTop.hom.comp (scalar (V.hom ≫ c))) (((χ a).toMul : Rˣ) : R) =
    scalar (r ≫ p) (((δ a).toMul : Sˣ) : S)
  rw [← scalar_comp, e, scalar_specMap, RingHom.comp_apply, hd]

private theorem units_pushforward :
    (map c χ ≫ kernel.ι (etaleMultiplicativeGroupPower Y n)) ≫
        etaleMultiplicativeGroupToPushforward f =
      (etaleAbelianPullbackPushforwardAdjunction f).homEquiv _ _
        ((etaleAbelianPullbackConstantIso f).hom.app A) ≫
          (etaleAbelianPushforward f).map
            (map p δ ≫ kernel.ι (etaleMultiplicativeGroupPower X n)) := by
  apply pushforward_ext f (etaleMultiplicativeGroupSheaf X)
  exact value_pullback f c p φ h χ δ hd

/-- The comparison maps in compatible coordinates commute with
pullback, including change of the base ring. -/
theorem pullback_map :
    (etaleAbelianPullback f).map (map c χ) ≫ etaleRootsOfUnityPullback f n =
      (etaleAbelianPullbackConstantIso f).hom.app A ≫ map p δ := by
  let L := etaleAbelianPullback f
  let adj := etaleAbelianPullbackPushforwardAdjunction f
  let e := (etaleAbelianPullbackConstantIso f).app A
  let bY := map c χ ≫ kernel.ι (etaleMultiplicativeGroupPower Y n)
  let bX := map p δ ≫ kernel.ι (etaleMultiplicativeGroupPower X n)
  have t := adj.homEquiv_naturality_right_square bY (etaleMultiplicativeGroupToPushforward f)
    (adj.homEquiv _ _ e.hom) bX (units_pushforward f c p φ h χ δ hd)
  rw [Equiv.symm_apply_apply] at t
  have hu : L.map bY ≫ etaleMultiplicativeGroupPullback f = e.hom ≫ bX := t
  apply (cancel_mono (kernel.ι (etaleMultiplicativeGroupPower X n))).mp
  calc
    _ = L.map (map c χ) ≫
        (L.map (kernel.ι (etaleMultiplicativeGroupPower Y n)) ≫
          etaleMultiplicativeGroupPullback f) := by
      rw [Category.assoc, etaleRootsOfUnityPullback, kernel.lift_ι]
    _ = L.map bY ≫ etaleMultiplicativeGroupPullback f := by
      rw [Functor.map_comp, Category.assoc]
    _ = e.hom ≫ bX := hu
    _ = _ := (Category.assoc _ _ _).symm

/-- In cohomology, specialization from a system of constant roots acts
through the original pullback on the Kummer kernel. -/
theorem pullback_cohomology (i : ℕ)
    (a : Sheaf.H.{u} ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj A) i) :
    Sheaf.H.map (map p δ) i (constantCohomologyPullback f A i a) =
      etaleRootsOfUnityCohomologyPullback f n i (Sheaf.H.map (map c χ) i a) := by
  let CY := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj A
  let e := (etaleAbelianPullbackConstantIso f).app A
  let z := etaleAbelianCohomologyPullbackMap f CY i a
  have hnat := etaleAbelianCohomologyPullbackMap_naturality f (map c χ) i a
  change Sheaf.H.map (map p δ) i (Sheaf.H.map e.hom i z) =
    Sheaf.H.map (etaleRootsOfUnityPullback f n) i
      (etaleAbelianCohomologyPullbackMap f (etaleRootsOfUnitySheaf Y n) i
        (Sheaf.H.map (map c χ) i a))
  calc
    _ = Sheaf.H.map (e.hom ≫ map p δ) i z :=
      (Sheaf.H.map_comp_apply e.hom _ z).symm
    _ = Sheaf.H.map
        ((etaleAbelianPullback f).map (map c χ) ≫ etaleRootsOfUnityPullback f n) i z :=
      congrArg (fun t => Sheaf.H.map t i z) (pullback_map f c p φ h χ δ hd).symm
    _ = Sheaf.H.map (etaleRootsOfUnityPullback f n) i
        (Sheaf.H.map ((etaleAbelianPullback f).map (map c χ)) i z) :=
      Sheaf.H.map_comp_apply _ _ z
    _ = _ := congrArg (Sheaf.H.map (etaleRootsOfUnityPullback f n) i) hnat.symm

end EtaleCohomology.KummerCoordinates
