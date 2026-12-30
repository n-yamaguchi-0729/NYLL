/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Full
public import Nyll.EtaleHomotopy.Finiteness.FiniteLimits
public import Nyll.EtaleHomotopy.Hypercover.SimplicialEqualizer
public import Nyll.EtaleHomotopy.Hypercover.Coextension

/-!
# Operations preserving noetherian hypercovers

Path objects use a finite diagram of nondegenerate simplices of a
prism. Products and homotopy equalizers are then ordinary pullbacks in
each degree. Coextension from one row uses only finitely many factors
in each bidegree, though their number need not be bounded.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Hypercover.Noetherian

variable {S T : Scheme.{u}} {U : Hypercover S} {V W : Hypercover T}

theorem const [AlgebraicGeometry.IsNoetherian S] : (Hypercover.const S).Noetherian :=
  fun _ => inferInstanceAs (AlgebraicGeometry.IsNoetherian S)

theorem fiberProduct (hu : U.Noetherian) (hv : V.Noetherian) (hw : W.Noetherian)
    {f : S ⟶ T} (φ : U.Hom W f) (ψ : V.Hom W (𝟙 T)) (h : ψ.IsSpecial) :
    (Hypercover.fiberProduct φ ψ h).Noetherian := by
  intro n
  have := hu n
  have := hv n
  have := hw n
  exact isNoetherian_pullback (φ.app n trivial) (ψ.app n trivial)

theorem product [AlgebraicGeometry.IsNoetherian T] (hv : V.Noetherian) (hw : W.Noetherian) :
    (V.product W).Noetherian :=
  hv.fiberProduct hw const V.toBase W.toBase W.isSpecial_toBase

attribute [local instance] EtaleDiagram.cellFintype

theorem cotensor [AlgebraicGeometry.IsNoetherian T] (hv : V.Noetherian) (K : SSet.{u})
    [K.Finite] [K.Nonsingular] : AlgebraicGeometry.IsNoetherian (V.cotensor K) :=
  isNoetherian_limitOver (V.cellIsLimit K) (inferInstanceAs (Etale (V.cotensorπ K)))
    (fun i => hv i.unop.dim)

theorem pathObject [AlgebraicGeometry.IsNoetherian T] (hv : V.Noetherian) :
    V.pathObject.Noetherian :=
  fun n => hv.cotensor (prism n)

theorem homotopyEqualizer [AlgebraicGeometry.IsNoetherian T] (hu : U.Noetherian)
    (hv : V.Noetherian) {f : S ⟶ T} (φ ψ : U.Hom V f) :
    (Hypercover.homotopyEqualizer φ ψ).Noetherian :=
  hu.fiberProduct hv.pathObject (hv.product hv)
    (Hypercover.pair V V φ ψ) V.pathEndpoints V.isSpecial_pathEndpoints

theorem power [AlgebraicGeometry.IsNoetherian S] [AlgebraicGeometry.IsNoetherian T]
    (hv : V.Noetherian) {J : Type} [Finite J] (f : J → (S ⟶ T)) :
    (Power.hypercover f V).Noetherian := by
  let _ := Fintype.ofFinite J
  intro n
  have := hv n
  exact isNoetherian_limitOver (Wide.isLimitFan fun j => pullback.fst (f j) (V.π n trivial))
    (inferInstanceAs (Etale (Power.π f (V.π n trivial))))
    (fun j => isNoetherian_pullback (f j.as) (V.π n trivial))

end Hypercover.Noetherian

namespace SimplicialHypercover.Noetherian

variable {X Y : SimplicialObject Scheme.{u}} {U : SimplicialHypercover X}
  {V W : SimplicialHypercover Y}

theorem const (hb : NoetherianLevels X) : (SimplicialHypercover.const X).Noetherian :=
  fun s _ => hb s

theorem product (hb : NoetherianLevels Y) (hv : V.Noetherian) (hw : W.Noetherian) :
    (V.product W).Noetherian := by
  intro s
  have := hb s
  exact (hv.row s).product (hw.row s)

theorem pathObject (hb : NoetherianLevels Y) (hv : V.Noetherian) :
    V.pathObject.Noetherian := by
  intro s
  have := hb s
  exact (hv.row s).pathObject

theorem homotopyEqualizer (hb : NoetherianLevels Y) (hu : U.Noetherian) (hv : V.Noetherian)
    {f : X ⟶ Y} (φ ψ : U.Hom V f) :
    (SimplicialHypercover.homotopyEqualizer φ ψ).Noetherian := by
  intro s
  have := hb s
  exact (hu.row s).homotopyEqualizer (hv.row s) (φ.app s) (ψ.app s)

/-- Noetherianity is preserved by the right adjoint to row evaluation. -/
theorem coextend (hb : NoetherianLevels X) (s : SimplexCategoryᵒᵖ)
    {A : Hypercover (X.obj s)} (ha : A.Noetherian) :
    (SimplicialHypercover.coextend X s A).Noetherian := by
  intro t
  have := hb s
  have := hb t
  exact ha.power fun a : t ⟶ s => X.map a

end SimplicialHypercover.Noetherian

end EtaleHomotopy
