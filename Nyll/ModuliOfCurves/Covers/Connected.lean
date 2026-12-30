/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Fiber
public import StacksFrontier.AlgebraicGeometry.Descent.OpenImmersionEtaleDescent

/-!
# Connectedness detected on test schemes

A clopen subset of a stack gives a compatible family of clopens on its
tests. Connectedness in these terms forces a finite étale cover with an
empty geometric fiber to be empty everywhere. No connectedness assumption
on the individual test schemes is needed.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}}

/-- Nonemptiness and absence of nontrivial clopens compatible with all transitions. -/
class TestConnected (r : D ⥤ Scheme.{u}) : Prop where
  /-- There is a point on some test. -/
  point : ∃ d, Nonempty (r.obj d)
  /-- Any compatible family of clopen subsets is everywhere empty or everywhere full. -/
  clopen : ∀ U : ∀ d, Set (r.obj d), (∀ d, IsClopen (U d)) →
    (∀ ⦃d e⦄ (f : d ⟶ e), (r.map f) ⁻¹' U e = U d) →
    (∀ d, U d = ∅) ∨ (∀ d, U d = Set.univ)

/-- A connected test receiving an arrow from every test suffices. -/
theorem testConnected_of_chart (a : D) [ConnectedSpace (r.obj a)]
    (h : ∀ d, Nonempty (d ⟶ a)) : TestConnected r where
  point := ⟨a, inferInstance⟩
  clopen U hU ht := by
    rcases isClopen_iff.mp (hU a) with ha | ha
    · exact Or.inl fun d => by rw [← ht (h d).some, ha, Set.preimage_empty]
    · exact Or.inr fun d => by rw [← ht (h d).some, ha, Set.preimage_univ]

variable (X : Cover r)

/-- The scheme-theoretic map of a finite étale cover has clopen image on every test. -/
theorem clopen_range (d : D) : IsClopen (Set.range (X.proj.app d)) := by
  let : IsFiniteEtale (X.proj.app d) := X.finiteEtale d
  exact ⟨(X.proj.app d).isClosedMap.isClosed_range, (X.proj.app d).isOpenMap.isOpen_range⟩

/-- A cover with no points over any test is initial. -/
def initialOfEmpty (h : ∀ d, IsEmpty (X.total.obj d)) : IsInitial X := by
  have t (d : D) : IsInitial (X.total.obj d) := isInitialOfIsEmpty
  refine @IsInitial.ofUnique _ _ X (fun Y => ?_)
  exact
    { default :=
        ⟨{ app := fun d => (t d).to (Y.total.obj d)
           naturality := fun {d _} _ => (t d).hom_ext _ _ }, fun d => (t d).hom_ext _ _⟩
      uniq := fun _ => Hom.ext (NatTrans.ext (funext fun d => (t d).hom_ext _ _)) }

variable (d : D) {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ r.obj d)

/-- A single empty fiber forces the whole cover to be empty over a connected base. -/
theorem empty_of_fiber [TestConnected r] (h : IsEmpty ((fiber r d ξ).obj X)) :
    ∀ e, IsEmpty (X.total.obj e) := by
  have ht : ∀ ⦃a b⦄ (f : a ⟶ b), (r.map f) ⁻¹' Set.range (X.proj.app b) =
      Set.range (X.proj.app a) :=
    fun {_ _} f => (AlgebraicGeometry.range_snd_of_isPullback (X.cartesian f)).symm
  rcases TestConnected.clopen (r := r) _ (clopen_range X) ht with he | hall
  · exact fun e => ⟨fun x => Set.notMem_empty _ ((he e) ▸ Set.mem_range_self
      (f := X.proj.app e) x)⟩
  · let s : Spec (.of Ω) := Classical.choice inferInstance
    have hs : s ∈ Set.range (pullback.snd (X.proj.app d) ξ) := by
      rw [Scheme.Pullback.range_snd, hall, Set.preimage_univ]
      exact Set.mem_univ _
    obtain ⟨x, _⟩ := hs
    exact (h.false x).elim

end Nyll.ModuliOfCurves.Cover
