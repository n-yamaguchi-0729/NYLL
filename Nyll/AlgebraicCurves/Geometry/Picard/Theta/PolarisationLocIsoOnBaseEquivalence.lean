/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati

/-!
# Polarisation Loc Iso On Base equivalence
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Picard.Proofs.Polarisation_LocIsoOnBase_equivalence

noncomputable section

open _root_.CategoryTheory
open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Polarisation

universe u

namespace LocIsoOnBaseEquivSol

variable {S : Type u} [CommRing S] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of S))

/-- The restriction of a local module isomorphism to a smaller open of the base. -/
def restrictIso {M M' : X.Modules} {U V : (Spec (CommRingCat.of S)).Opens} (hVU : V ≤ U)
    (e : (Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj
      M') :
    (Scheme.Modules.pullback (g ⁻¹ᵁ V).ι).obj M ≅ (Scheme.Modules.pullback (g ⁻¹ᵁ V).ι).obj M' :=
  let hle := g.preimage_mono hVU
  let restrict := Scheme.Modules.pullback (X.homOfLE hle)
  let compare := Scheme.Modules.pullbackComp (X.homOfLE hle) (g ⁻¹ᵁ U).ι ≪≫
    Scheme.Modules.pullbackCongr (X.homOfLE_ι hle)
  Iso.isoCongr (compare.app M) (compare.app M') (restrict.mapIso e)

end LocIsoOnBaseEquivSol

open Filter LocIsoOnBaseEquivSol in
/-- Local isomorphism on the base is an equivalence, since an isomorphism persists on smaller
open neighborhoods. -/
theorem _root_.AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence
    {S : Type u} [CommRing S] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of S)) :
    Equivalence (LocIsoOnBase g) := by
  let Base := Spec (CommRingCat.of S)
  let Nbhd (s : Base) := {U : Base.Opens // s ∈ U}
  let R (U : Base.Opens) : X.Modules → X.Modules → Prop := fun M N =>
    IsIsomorphic ((Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj M)
      ((Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj N)
  have equiv (U : Base.Opens) : Equivalence (R U) :=
    (isIsomorphicSetoid _).iseqv.comap (Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj
  have local_iff (M N : X.Modules) :
      LocIsoOnBase g M N ↔ ∀ s : Base, ∀ᶠ U : Nbhd s in atBot, R U.val M N := by
    refine forall_congr' fun s => ?_
    let _ : Nonempty (Nbhd s) := ⟨⟨⊤, trivial⟩⟩
    let _ : IsCodirectedOrder (Nbhd s) :=
      ⟨fun U V => ⟨⟨U.val ⊓ V.val, ⟨U.property, V.property⟩⟩,
        show U.val ⊓ V.val ≤ U.val from inf_le_left,
        show U.val ⊓ V.val ≤ V.val from inf_le_right⟩⟩
    rw [atBot_basis.eventually_iff]
    exact ⟨fun ⟨U, hs, h⟩ => ⟨⟨U, hs⟩, trivial, fun _ hVU => h.map (restrictIso g hVU)⟩,
      fun ⟨U, _, h⟩ => ⟨U.val, U.property, h (x := U) Set.self_mem_Iic⟩⟩
  refine ⟨fun M => (local_iff _ _).2 ?_, fun h => (local_iff _ _).2 ?_,
    fun h h' => (local_iff _ _).2 ?_⟩
  · exact fun _ => Eventually.of_forall fun U => (equiv U.val).refl M
  · exact fun s => ((local_iff _ _).1 h s).mono fun U => (equiv U.val).symm
  · exact fun s => (((local_iff _ _).1 h s).and ((local_iff _ _).1 h' s)).mono
      fun U hU => (equiv U.val).trans hU.1 hU.2

namespace LocIsoOnBaseEquivSol

variable {S : Type u} [CommRing S] {X : Scheme.{u}}
  {g : X ⟶ Spec (CommRingCat.of S)} in
theorem trans {M M' M'' : X.Modules} (h : LocIsoOnBase g M M') (h' : LocIsoOnBase g M' M'') :
    LocIsoOnBase g M M'' :=
  (LocIsoOnBase.equivalence g).trans h h'

end LocIsoOnBaseEquivSol

end
end AlgebraicCurves.Geometry.Picard.Proofs.Polarisation_LocIsoOnBase_equivalence
end ProofImplementation
